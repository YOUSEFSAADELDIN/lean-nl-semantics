# Noun encodings compared: does nouns-as-types buy anything?

The end-to-end pipeline states every claim with nouns as predicates over
one domain, under opaque fused names (`competentLegalAuthority`). This
directory asks whether stating the *same* parsed sentences with nouns as
types (MTT) changes what follows. Everything before the semantic target is
held fixed: the parser, the ranker, discourse resolution, the readings,
the lexical classes, and the prover.

FraCoq, whose authors also develop nouns as types, states nouns as
predicates and leaves the comparison open: "Working on the common nouns
as Types approach is left for future work, and we hope that results will
shed light on the theoretical advantages of the two approaches"
(Bernardy & Chatzikyriakidis, IWCS 2017, n. 2). The reason they give is
that testing whether an object belongs to a noun "as a proposition" is
tricky to encode compositionally with nouns as types; here that is
`IsA` (the propositional form of a judgement, `MTT/Judgments.lean`).

## The encodings

Each is produced from the pipeline's resolved trees by its own renderer:

| | nouns | adjectives | prior work |
|---|---|---|---|
| **F** fused (the pipeline today) | opaque predicate per noun phrase (`competentLegalAuthority : A → Prop`) | part of the name; `background.py` adds the entailments | this repo |
| **P** extensional Montague | `N : E → Prop` | intersective `E → Prop`; others predicate modifiers `(E → Prop) → E → Prop` | Montague; linglib |
| **W** intensional Montague | `N : W → E → Prop`, premises at `w₀` | intersective `W → E → Prop`; others `(W → E → Prop) → W → E → Prop` | Montague (PTQ) |
| **M** MTT | codes `N : CN` with carriers `El N` and `emb N : El N → E` | intersective `E → Prop`; others indexed by the noun, `(n : CN) → El n → Prop` | Luo; Chatzikyriakidis & Luo |

All four use the same lexical classes (`background.py`'s `INTERSECTIVE`,
`EXTENSIONAL_SUBSECTIVE`, `PRIVATIVE`; every other adjective subsective),
and each states the facts its encoding does not supply as explicit,
counted postulates:

- **subsectivity** ("a competent N is an N"): a postulate in P and W, one
  per adjective; *built in* in M (an element of `El N` is an N).
- **privativity** ("a former N is not an N"): a postulate in all four.
- **extensional subsectivity** ("fat" depends only on the noun's members,
  FraCoq's `ExtensionalSubsectiveA`): free in P (and so, wrongly, for
  every adjective); a postulate in W and M.
- the **degree lexicon** (contraries, comparatives): the same postulates
  in all four.

## What is measured

1. Matched and wrong answers per section, with one generic prover for all
   encodings (the pipeline's specialised tactics are built for F's shape;
   F is also reported with them, separately).
2. **Commitments**: whether an encoding makes a wrong answer *valid*, not
   just whether the prover finds it. `MTT/Intensionality.lean` proves P
   forces FraCaS 215 to "yes" (`extensional_forces_215`); the comparison
   checks that against the generated claims.
3. **Postulates**: how many stipulated facts each encoding needs for the
   answers it gets.
4. **What each can state at all** (Phase 1b): dependent anaphora as
   Σ-types (`MTT/DependentAnaphora.lean`) against F's stipulated
   functions.

## Predictions, stated before the results

- Section 5: P answers 215 wrongly (it is valid in P); F, W and M get
  214 and 215 right. M needs no subsectivity postulates; W and P need one
  per subsective adjective. Otherwise the four agree.
- Section 3: F, P and W need a stipulated function per possessive or
  dependency ("her workstation"); M states the same problems with Σ-types
  and no stipulation. Classically the claims are equivalent, so accuracy
  should not differ; what differs is what is assumed. M misses 133
  (maximality), which F gets through its E-type description.
- Overall: no accuracy edge for M over W, a validity edge over P, and
  fewer postulates than either.

## Phase 1a results: Section 5 (CI run 38113017348)

All 23 problems, from the pipeline's own parses. "Matched" is with one
generic prover (`aesop`, then `grind`). "Valid" adds what
`Commitments.lean` settles by hand: a claim proved valid, or refuted by a
countermodel.

| | generic prover: matched | wrong | valid answers: matched | wrong | postulates |
|---|---|---|---|---|---|
| F (pipeline, background knowledge) | 21/23 | 0 | 21/23 | 0 | 38 background facts |
| P (extensional Montague) | 21/23 | 0 | **20/23** | **1** (215: "yes" is valid) | 53 |
| W (intensional Montague) | 21/23 | 0 | 21/23 | 0 | 65 |
| M (MTT) | 16/23 | 0 | 21/23 | 0 | **35** |

Every encoding misses 199 and 218 (gold yes). They need a default
comparison class for "successful" and "clever", which the shared lexicon
deliberately lacks.

What the predictions got right, and what they missed:
- **P commits to the wrong answer on 215, as predicted.** The prover does
  not find it, so P scores the same as the others. Its claim is valid,
  though (`p_215_valid`): with nouns as extensions, "competent" cannot
  tell coextensive nouns apart. A stronger prover would make P answer
  215 wrongly.
- **W and M leave 215 open, as predicted**, each with a countermodel.
- **M needs the fewest postulates**: 35, against 53 for P and 65 for W.
  Subsectivity ("a competent N is an N") is built into M's types, and is
  a postulate per adjective in P and W. W also needs the extensionality
  of dimensional adjectives as a postulate, which P gets as a theorem
  (for every adjective, which is the problem).
- **Not predicted: M is harder for a generic prover.** Its premises
  relate nouns only through their embeddings into individuals
  (`eAnimal a = eMouse m`), so a proof needs identity reasoning that
  `aesop` and `grind` did not find on five problems (202, 210, 211, 212,
  214). All five are valid in M (proved in `Commitments.lean`). This is
  a real cost of the encoding, but to automation, not to what it
  entails. A first version stated M's modified nouns as subtypes and
  did no better (CI run 38109159944); currying them changed nothing.

So on Section 5: no accuracy edge for M over intensional Montague; an
edge in validity over extensional Montague (215); the fewest postulates;
and a cost in proof automation. These are development-set problems,
and Section 5 is small.

## Phase 1b results: Section 3 (CI run 38120599283)

The 11 Section 3 problems the pipeline reaches through possessives,
dependencies and pronouns (114-120, 131-133, 138). Both encodings follow
the pipeline's own resolution decisions; they differ only in how a
dependency is stated.

| | generic prover: matched | wrong | valid answers: matched | stipulated functions | background facts | accommodated presuppositions |
|---|---|---|---|---|---|---|
| F (pipeline) | 10/11 | 0 | 10/11 | 7 | 3 | 6 (side premises) |
| M (dependent types) | 7/11 | 0 | 10/11 | **0** | **0** | 6 (Σ-hypotheses) |

Both miss 119 ("No student used her workstation" ⇒ not "Mary used a
workstation", gold no): she may have used someone else's.

- **No stipulated functions.** F states "her workstation" and "the cover
  page of R-95-103" with functions on every individual (`workstationOf,
  coverPageOf : A → A`). M states them as projections of Σ-typed proof
  objects: the premise "every report has a cover page" itself, as
  `(x : Report) → Σ' c : CoverPage, …`, applied to the proof that
  R-95-103 is a report.
- **No background facts.** F needs one for each of 120, 131 and 132
  ("chaired the meeting Smith attended" ⊑ "chaired a meeting", "rents a
  dedicated line" ⊑ "rents a line"). In M the first is a projection
  (`ev.1` is a meeting) and the second is subsectivity, built into the
  types.
- **The same presuppositions.** Where the context has no antecedent
  ("Mary used her workstation", with nothing about Mary before it),
  both accommodate the presupposition that she has one. F does it as a
  side premise about a stipulated function; M as a Σ-hypothesis
  restricted to the possessor.
- **The same accuracy, and the same automation cost as in Section 5.**
  The generic prover misses three M claims (118, 131, 132) that are
  valid (`Commitments.lean`): they need a proof object in the context
  projected, or a conjunction taken apart under one.
- **133 is not a test of maximality here.** The pipeline resolves "them"
  to the E-type description "all the computers GFI owns" before either
  encoding sees it, so both get 133. A projection alone would not
  (`MTT/DependentAnaphora.lean`'s `projection_misses_133`).

So on Section 3, as predicted: equal accuracy, and M states the same
problems without the stipulated functions and background facts F
needs. Classically the two are equivalent (a stipulated function exists
by choice whenever the Σ-premise holds), so this is a difference in what
is assumed, not in what follows.

**What the Section 3 saving is owed to: dependent types, checked (CI run
38683409778).** `gen_anaphora.py` also states the 11 problems in **D**,
nouns as predicates over one type of entities with M's Σ-typed premises
kept, as Dependent Type Semantics does (Bekki 2014; Tanaka et al. 2015).
"Every report has a cover page" is `(x : E) → report x → Σ' y : E,
coverPage y ∧ haveV x y` (`Section3D.lean`).

| | generic prover: matched | wrong | valid answers: matched | stipulated functions |
|---|---|---|---|---|
| F (pipeline: predicates, simple types) | 10/11 | 0 | 10/11 | 7 |
| M (nouns as types, dependent types) | 7/11 | 0 | 10/11 | **0** |
| D (nouns as predicates, dependent types) | **9/11** | 0 | 10/11 | **0** |

D needs no stipulated function: possessives and bridging definites are
projections of the premises' proof objects, as in M, each applied to the
proof that the possessor is of its noun. Each valid D answer is proved
in `Section3DCommitments.lean`. So the saving is owed to dependent
types, not to stating nouns as types. F needs stipulated functions
because it is stated in simple types. The generic prover also finds more
of D's answers than of M's (9 against 7). Phase 1b's automation cost
comes from M's embeddings (`eStudent x = mary`), not from the
projections.

## Findings so far (Phases 1a and 1b)

Across the 34 problems of Sections 5 and 3 the pipeline reaches, with the
parser, readings and lexicon held fixed:

| | Section 5: valid answers matched | Section 3: valid answers matched | wrong (valid) | stipulations |
|---|---|---|---|---|
| F (pipeline) | 21/23 | 10/11 | 0 | 38 background facts (S5); 7 functions and 3 background facts (S3) |
| P (extensional Montague) | 20/23 | - | **1** (215) | 53 postulates (S5) |
| W (intensional Montague) | 21/23 | - | 0 | 65 postulates (S5) |
| M (MTT) | 21/23 | 10/11 | 0 | **35** postulates (S5); **none** (S3) |

1. **No accuracy edge for M.** It matches intensional Montague semantics
   and the pipeline on every problem.
2. **A validity edge over extensional Montague.** Stating nouns as
   extensions makes the wrong answer to 215 valid (`p_215_valid`); M,
   like W, leaves it open (`m_215_not_valid`).
3. **The fewest stipulations.** In Section 5, subsectivity is built into
   M's types (35 postulates against 53 and 65). In Section 3, M states
   possessives and dependencies as projections of the premises' own
   proof objects, where F stipulates a function per possessive and
   background facts linking fused names. The Section 3 saving is owed to
   dependent types, not to nouns as types: D, nouns as predicates with
   the same Σ-typed premises, needs no stipulated functions either
   (Phase 1b).
4. **A cost in proof automation.** One generic prover finds 16/23 (S5)
   and 7/11 (S3) of M's answers against 21/23 and 10/11 of F's. Every
   miss is valid and proved by hand in `Commitments.lean`: M's premises
   relate nouns through their embeddings into individuals and through
   projections, which `aesop` and `grind` do not search well.

These are development-set problems, and both sections are small. The
differences in (3) are differences in what is assumed, not in what
follows: classically, a stipulated function exists by choice wherever
the Σ-premise holds.

## Phase 2 results: every problem the pipeline reaches (CI run 38176812855)

Phase 2 restates the pipeline's own claims, all 259 problems, with each
quantified noun as a type (`gen_lifted.py`, `Lifted.lean`, `Typed.lean`).
Nothing else changes: parse, readings, background knowledge and fused
names are F's. "Every Italian man wants..." becomes `EveryT eItalianMan
(fun _ => True) wantGreatTenor`, a quantifier over the type `ItalianMan`.
Verbs and adjectives stay predicates of individuals. Elsewhere, "x is an N"
is `IsA eN x`, meaning x is the individual of some element of `N`.

**Where the encoding can matter at all: 137 of the 259 problems.** The
other 122 never quantify over a noun. They only talk about named
individuals through fused names (`haveGenuineDiamond smith`), so their
lifted claim is F's, token for token (the generator checks). That covers
most of Sections 4 and 7-9: at the granularity the pipeline translates
to, there is no noun there to make a type of.

On the 137 (with background knowledge; 0 wrong answers in every row).
The first run (38125879289) also had 119, since refused by the
pipeline's name check; it was unmatched in every row, and no other
verdict changed. With every proof kernel-checked (CI run 38523449354), F
with the pipeline's prover matches 123, not 125: the proofs of 9 and 11
came from `exist_nl` and are rejected by the kernel (`EndToEnd/README.md`,
"The kernel check"). No other row changes:

| | pipeline's prover | generic prover (`aesop`, `grind`) |
|---|---|---|
| F (pipeline) | **123** | 104 |
| M (nouns as types) | 65 | 97 |
| M, rewritten into F's form first (`*_transfer`) | 95 | - |
| MInj (injective embeddings), rewritten first | 95 | - |

| problems | F, generic | M, generic | F, pipeline's prover | M, best |
|---|---|---|---|---|
| only every / some / no (63) | 60 | **60** | 60 | 60 |
| a counting determiner, `Many` or `Few` (74) | 44 | 37 | 63 | 37 |

1. **No accuracy edge for M, and no loss outside counting.** On the 63
   problems quantified only by every, some and no, M and F match the same
   60 problems under the generic prover. Every problem F gets and M
   misses has "at least", "exactly", "most", "both"/"neither", "more" or
   "many" over a typed noun.
2. **Counting is where nouns as types make a choice.** With nouns as
   types, "two Ns" counts elements of the type `N`. Two elements may
   be one individual, so this need not be two individuals: MTT's
   individuation question. `Typed.lean` proves:
   - every, some and no transfer to F's quantifiers unconditionally
     (`every_t`, `some_t`, `no_t`);
   - the counting determiners transfer when the embedding is injective
     (`atLeast_t`, ..., `more_t`, from `cardT_eq`);
   - without injectivity they need not (`counting_needs_injectivity`, a
     countermodel). Injectivity is sufficient, not shown necessary.

   So M with injective embeddings (MInj) states each problem as F does,
   with "n" read as `IsA eN`. Each predicate is `IsA` of its subtype's
   inclusion, so the two have the same valid claims. The exceptions are
   the opaque `Many` and `Few`, stated at every type in M. That step is
   now a theorem over a fragment (`Equivalence.lean`, below), not a
   check of each claim. F counts individuals without saying so; M has
   to state it, one postulate per counted noun.
3. **The gap is the prover's.** The pipeline's prover is built for F's
   syntax. Rewriting M's claims into F's quantifiers by the transfer
   lemmas recovers nothing beyond what the generic prover finds: 95
   with injectivity or without, against F's 123. The likely reason is
   that after the rewrite the restrictor is a term (`IsA eN`), not a
   predicate variable, and the pipeline's monotonicity and counting
   tactics look for variables. That has not been checked tactic by
   tactic. The generic prover, which
   neither encoding was tuned for, puts them closer: 104 against 97, the
   7-problem difference being counting problems.

So on the rest of FraCaS, as predicted, a tie on what follows. There is
no accuracy edge, and with injective embeddings no logical difference.
The one substantive difference is that nouns as types make the
individuation of counted nouns an explicit assumption. As in Phases
1a/1b, there is a real cost in automation that was built for predicates.

What this phase does not show:
- **The tie on every, some and no holds by construction.** M is F with
  each quantified noun lifted to a type, and the transfer lemmas prove
  the lift preserves those quantifiers; the experiment measures only
  how well each form is proved. The comparison of genuinely different
  noun encodings is Phase 1 (34 problems).
- **Injectivity changed no result on FraCaS**: 95 with it or without.
  The individuation point itself is not new: Chatzikyriakidis & Luo
  (2018) argue that common nouns need identity criteria precisely for
  counting. This phase mechanizes it; it does not discover it.
- **M here keeps F's fused names**: "Italian man" is one type, not an
  adjective applied to a noun, so MTT's treatment of modification is
  not tested (Phase 1a tests it on Section 5).

## The equivalence theorem (`Equivalence.lean`)

Phase 2's argument that M with injective embeddings and F validate the
same claims went determiner by determiner. `Equivalence.lean` proves it
for whole entailments, over a fragment closed under the connectives:

- predicates of individuals: verbs, "is an N", `⊤`, and their `∧`, `∨`
  and `¬`;
- formulas: every, some, no, most, both, neither, at least k, at most k
  and exactly k over a noun, with a restrictor and a scope; "more N
  that R are Q than are S"; a predicate of a named individual; and
  `¬`, `∧`, `∨`, `→`.

"Every N is an M" is a formula of the fragment, so lexical facts about
nouns are premises like any other.

Each formula has two meanings. In a predicate model (`PModel`), a noun is
a predicate of a finite domain and each determiner is the corpus's own
(`Every`, `AtLeast`, ...). In a typed model (`TModel`), a noun is a finite
type with an embedding into the domain. There each determiner is the
typed one (`EveryT`, `AtLeastT`, ...) and "is an N" is `IsA`.

- **`valid_iff`**: an entailment from a list of premises is valid over
  all typed models with injective embeddings exactly when it is valid
  over all predicate models. A typed model is read as the predicate
  model of its images (`TModel.shadow`), and the two satisfy the same
  formulas (`TModel.sat_iff_shadow`, by `det_transfer` and
  `more_transfer`). A predicate model is read as the typed model of its
  subtypes (`PModel.lift`), whose shadow is the model itself
  (`PModel.lift_shadow`). That reading of a predicate as a type is the
  linglib bridge's `CN'` (`bridge/LinglibBridge.lean`), whose
  `CN'.intersective_widen` is also the general form of Phase 3's result
  on intersective adjectives.
- **`not_valid_without_injectivity`**: dropping injectivity breaks the
  equivalence, when the typed models count elements of a noun's type.
  Counting individuals instead removes the condition altogether
  (`validI_iff`, Phase 4). Injectivity is the axiom Chatzikyriakidis &
  Luo (2015, n. 9 and Appendix A) add to their Coq development to count
  books as physical and as informational objects. By `valid_iff`, it is
  exactly the condition under which their account validates what the
  predicate account does (`paper/A-literature.md`). The premises are "at least two n", "every n is an m",
  "every n is v" and "at most one m is v". With predicates they are
  inconsistent, so they entail "some n is nothing" (`pvalid_NI`). A
  typed model whose two elements of `n` are one individual satisfies
  them and not the conclusion.

What it does not cover:

- It is about the fragment, not the corpus or the pipeline's claims. No
  claim is translated into `Formula`, so it does not certify any Phase 2
  verdict. It says what Phase 2's MInj row should find: the same valid
  claims as F, where the claims fall in the fragment.
- It leaves out `Many` and `Few` (opaque, and stated at every type in
  M), anaphora (Phase 1b), and adjectives that take the noun as an
  argument (Phase 1a). Those are where the encodings were found to
  differ, and none is in the fragment.
- Verbs here are one-place. Phase 5 (`Relational.lean`) extends the
  fragment and both theorems to two-place verbs, nested quantifiers
  and identity.
- Injectivity is shown sufficient, and its absence is shown to break
  the equivalence on one entailment. The exact condition, for nouns
  that count by any identity criterion, is the characterization in
  Phase 4 (`Characterization.lean`).

## Phase 3 results: the modified nouns of Section 1 (CI run 38622015149)

The lexical-premise audit found 8 problems whose hand-written proof needs
an added premise that a modified noun is a kind of the noun: 29, 55, 57,
59, 63, 70, 76 and 80 ("an Irish delegate is a delegate"). The pipeline
reaches all 8 and supplies the same fact as background knowledge,
because it states "Irish delegate" as one fused name, `irishDelegate`.
Phase 3 asks which encodings supply the fact themselves.

`gen_modified.py` starts from F's own claims without background
knowledge, so the parse, the readings, the determiners and the verb
phrases are F's. It restates only the fused names that the pipeline's
trees build from an adjective and a noun (and, in 29, from "used to be"
and such a noun). It uses the adjective classes of `background.py`, as
Phase 1a does:

- **P**: "Irish delegate" is `fun x => delegate x ∧ irish x`. "Leading
  businessman" is `leading businessman`, with subsectivity a postulate.
- **W**: as P, with the decomposed nouns and adjectives as intensions at
  `w₀`; "leading" takes the noun's intension.
- **M**: P's claim lifted as in Phase 2, so "some Irish delegate" is
  `SomeT eDelegate (fun x => irish x) …`. "Leading" is indexed by the
  type `Businessman`, as in Phase 1a, so subsectivity is built in.

"Used to" is an opaque operator in all three, with one counted postulate:
it is upward monotone.

| | pipeline's prover | generic prover | valid answers | stipulated facts |
|---|---|---|---|---|
| F, no background knowledge | 0/8 | 0/8 | 0/8 (argued) | 0 |
| F, background knowledge | **7/8** | 2/8 | 7/8 | 8 background facts |
| P (extensional Montague) | 2/8 | 2/8 | 7/8 | 2 (29: subsectivity, "used to") |
| W (intensional Montague) | 2/8 | 2/8 | 7/8 | 2 (29: subsectivity, "used to") |
| M (MTT) | 1/8 (after `Pullback.lean`) | 1/8 | 7/8 | **1** (29: "used to") |

No row gives a wrong answer. "Valid answers" adds the claims proved by
hand in `ModifiedCommitments.lean` (built in CI run 38625945101). F
without background knowledge is not valid on any of the 8, since nothing
relates its fused names (`irishDelegate`, `delegate`). That is argued,
not shown by countermodels. None of the encodings gets 76:
its second reading treats "few" as the opaque `Few`, whose one postulate
lets the scope shrink but not the restrictor. F with background knowledge
misses it for the same reason.

1. **7 of the 8 premises come from fused names, not from nouns as
   predicates.** In 55, 57, 59, 63, 70, 76 and 80 the adjective is
   intersective (Irish, Portuguese, Scandinavian, female). Any encoding
   that builds "Irish delegate" from "Irish" and "delegate" has "an
   Irish delegate is a delegate" for free, P and W as much as M. Only F
   needs it stated, because `irishDelegate` and `delegate` are
   unrelated names. This corrects the audit, which credited all 8 to
   nouns as types.
2. **Only 29 tells M apart.** "Leading" is subsective. P and W need a
   postulate that a leading businessman is a businessman; M has it in
   the types. That is Phase 1a's subsectivity result again, on one
   Section 1 problem.
3. **M's counting needs no injectivity here.** In each counting problem
   the premise and the hypothesis count the same noun's type ("at least
   three female commissioners", "at least three commissioners"), so
   `cardT_mono` settles them with no condition on the embedding. The
   individuation question of Phase 2 arises only when two different
   nouns are counted against each other.
4. **The cost is automation, for all three decomposed encodings.** The
   pipeline's prover gets 7 of F's claims with background knowledge but
   only 2 of P's and W's and 1 of M's, the same claims stated
   compositionally. Every miss is a counting claim or M's 29, and all are
   valid. The prover's monotonicity tactics expect a plain predicate as
   the restrictor, and here the restrictor is `fun x => delegate x ∧
   irish x`, or a typed count. The pipeline's prover is built for F's
   fused names. Reading M's counts on the noun's own type
   (`Pullback.lean`) did not help.

What this phase does not show:
- 8 problems is a small set, and all are development problems.
- The verb phrases stay fused, as F has them: "won the contract from
  APCOM" is still one name. So the audit's 3 object-noun premises (17,
  24, 328) are not tested.

## Phase 4 results: individuation and copredication (`Copredication.lean`, CI run 38659837431)

FraCaS does not test the cases Chatzikyriakidis & Luo use to argue for
nouns as types. Phase 4 states three small problems from that
literature and settles each claim in Lean in three encodings. The phase
reads the MTT core's `Individuation.lean` and `DotTypes.lean` without
changing them.

Sources. I1 is Gotham's (2017, §3.3.2, ex. 100) argument "John picked
up three books. John mastered every book. ⇒ John mastered three books",
which he judges invalid (three copies of one text), with "every book he
picked up" for "every book". Gotham (§4.3, n. 34) also shows that
Chatzikyriakidis & Luo's (2015) nouns-as-types account, which counts
elements of the type `Book`, makes that argument valid. Chatzikyriakidis
& Luo (2018) answer with common nouns as setoids: a noun comes with an
identity criterion, set by the domain of the predicate applied to it
("pick up" counts by physical sameness, "master" by informational
sameness; their (39)-(43)). M below is that account for these
sentences. The anthology case behind I2 (one volume, several texts) is
Asher's (2011), discussed by Gotham (2017, Figs. 3 and 5) and by
Chatzikyriakidis & Luo (2018, n. 4), who adopt it while saying they
incline to think a physically identical book cannot be informationally
different.

- **I1** "John picked up two books. John mastered every book he picked
  up." ⇒ "John mastered two books." Not entailed: the two books may be
  two copies of one text. This is the contrast `MTT.v` Part 7 states
  (CL20 §5.3.1): "picked up two books" counts physical objects,
  "mastered two books" counts texts.
- **I2** "John mastered two books. John picked up every book he
  mastered." ⇒ "John picked up two books." The mirror image: not
  entailed if one volume can hold two texts (an anthology).
- **C1** "John picked up and mastered some book." ⇒ "John mastered some
  book." Copredication without counting, as a control.

The encodings:
- **P**: one domain of individuals, counted by the corpus's `AtLeast`;
  "picked up" and "mastered" are predicates of the same individuals.
- **P+**: P with a stipulated function `textOf` and a determiner that
  counts through it.
- **M**: dot types, as in `DotTypes.lean`. "Picked up" is a predicate of
  a book's physical aspect, "mastered" of its informational aspect, and
  each counts by its own aspect's identity (`TwoBy`, which is `MTT.v`'s
  `countGe2` restricted to a predicate).

| | I1 (two copies, one text) | I2 (one volume, two texts) | C1 (copredication only) |
|---|---|---|---|
| P (one domain) | **valid: commits to "yes"** | valid | valid |
| P+ (stipulated `textOf`) | open | - | - |
| M (dot types) | open; valid if each text has one volume | open; valid if each volume has one text | valid |

1. **P answers I1 wrongly, and the claim is valid in P**
   (`P_I1_valid`). With one domain and one count, "picked up two books"
   and "mastered two books" count the same individuals whenever the
   same books are picked up and mastered. Nouns as types without
   identity criteria do the same (Gotham's point about Chatzikyriakidis
   & Luo 2015; `validI_iff` below shows why, for a whole fragment). The
   difference is the identity criteria, as Chatzikyriakidis & Luo
   (2018) argue, not the types.
2. **M leaves I1 and I2 open, and makes each one's assumption
   explicit.** I1's countermodel is `MTT.v`'s own two copies of one text
   (`M_I1_not_valid`, from `MTT.two_books_phy` and
   `MTT.not_two_books_info`). I2's is one volume holding two texts. I1
   becomes valid once each text has one volume, and I2 once each volume
   has one text (`M_I1_valid_of`, `M_I2_valid_of`). P assumes both
   without saying so.
3. **Predicates can match M, at a price.** P+ leaves I1 open too
   (`P2_I1_not_valid`), but it needs a stipulated identity function and
   a determiner that counts through it. That is MTT's identity
   criterion restated inside the predicate encoding, the same pattern
   as Phase 1b's stipulated functions.
4. **Copredication alone changes nothing.** C1 is valid in P and in M
   (`P_C1_valid`, `M_C1_valid`). The encodings part only when
   copredication meets counting.

This also changes how the equivalence theorem's limit should be read.
`not_valid_without_injectivity` shows the encodings part when two
elements of a noun's type are one individual. Phase 4 shows that this is
what individuation needs: two copies are two books physically and one
book informationally. Injectivity is the assumption that a noun counts
by the individuals' own identity, which P makes for every noun and every
verb.

**For every number (`Counting.lean`, CI run 38666051248).** `countBy f P`
counts the things that are `P` by the criterion "same `f`-value". With
the individuals' own identity it is the corpus's `card`, and at two it is
`TwoBy` (`countBy_of_injective`, `countBy_two_iff`). The results above
hold for every `n ≥ 2`. P makes I1 and I2 valid for every `n`
(`P_I1_valid`, `P_I2_valid`). M leaves both open for every `n ≥ 2`, with
`n` copies of one text and one volume holding `n` texts as
countermodels (`M_I1_not_valid`, `M_I2_not_valid`). I1 becomes valid
once a book's text determines its volume, and I2 once its volume
determines its text (`M_I1_valid_of`, `M_I2_valid_of`). P+ with a
stipulated function to a sort of texts leaves I1 open for every
`n ≥ 2` (`P2_I1_not_valid`).

**The equivalence without injectivity (`Counting.lean`).** The same
counting removes the equivalence theorem's condition. Let the typed
models' counting determiners count individuals: two elements of a
noun's type that are one individual count once (`countI`). Then nouns as
types and nouns as predicates validate exactly the same entailments of
the fragment, with no condition on the embeddings (`validI_iff`). The
key step is that counting a noun's elements by their individuals is
counting the individuals of that noun (`countBy_emb`). With injective
embeddings the two ways of counting agree (`TModel.satI_iff_sat`), so
`valid_iff` is the special case. The example that fails without
injectivity holds again (`tvalidI_NI`).

So what separates the encodings in counting is the identity criterion a
noun counts by, not types as such. Counting by the individuals' own
identity, nouns as types say what predicates say, in the whole fragment.
Counting by another criterion, as "mastered three books" counts texts,
they say what one-domain predicates cannot.

**The characterization (`Characterization.lean`).** The converse holds
too, so the last paragraph is exact. Let each noun count by an
arbitrary identity criterion: a function `crit n` from its type, with
two elements counting as one when it gives them the same value
(`CModel`, `CModel.satC`). Fix the nouns, their types, embeddings and
criteria. Then the typed semantics and the predicate semantics agree on
every formula of the fragment, under every interpretation of the verbs,
**if and only if** each criterion identifies two elements exactly when
they are one individual (`CModel.agree_iff_kernel`).

- Sufficiency (`CModel.satC_iff_shadow_of_kernel`): such a criterion
  counts what `countI` counts (`countBy_eq_of_kernel`), and
  `TModel.sat_iff_shadowI` applies.
- Necessity (`CModel.kernel_of_agree`): a criterion can differ from
  individual identity in two ways, and one sentence detects each.
  - If it **splits an individual** (Luo's passengers: one person on two
    journeys), "at most one N is v" is true with predicates and false by
    the criterion, with `v` true of that individual only.
  - If it **merges individuals** (Gotham's books counted as texts: two
    copies of one text), "at least two N are v" is true with predicates
    and false by the criterion, with `v` true of the two individuals
    only.
- `valid_iff`'s injectivity is the case of a noun that counts its type's
  own elements, the criterion `id` (`injective_iff_kernel_id`).

The statement is per frame, under all interpretations of the verbs. It
needs one verb in the vocabulary to state the two sentences. It does
not say which entailments separate the encodings for a given frame and
a fixed interpretation of the verbs.

**Four checks from the literature (`Criteria.lean`, CI run 38671403438).**
`paper/A-literature.md` has the sources.

- **Gotham's (100) and (103), in his wording, for every `n`.** (100)
  ("...mastered every book ⇒ mastered `n` books") is invalid with dot
  types for `n ≥ 2` and valid with one-domain predicates. (103) ("...defaced
  every book ⇒ defaced `n` books") is valid in both, since both verbs
  count physical objects.
- **Luo's (2012) passengers.** "EasyJet transported `n` passengers ⇒
  `n` persons" is invalid with a passenger type embedded in the persons
  (one person on `n` journeys), and its converse is valid. With
  one-domain predicates it is valid.
- **Double distinctness.** "John picked up and mastered `n` books" is
  stated as `n` books distinct physically and informationally
  (`AtLeastBoth`). It entails "picked up `n` books" and "mastered `n`
  books" (Gotham's (122)-(123)). It is exactly Chatzikyriakidis & Luo's
  (2018) `Three` over their dot-setoid (`atLeastDot_iff`), so the two
  accounts agree on it.
- **The dot-setoid's relation is not transitive.** Chatzikyriakidis &
  Luo (2018, p. 135) say "same volume or same text" "does result in an
  equivalence relation". It does not: two copies of one text in
  different volumes, plus a second text bound into one of the volumes
  (`dotSame_not_transitive`). It is transitive once each volume has one
  text (`dotSame_trans_of`), the view their n. 4 inclines to. Their
  `Three` uses only pairwise distinctness, so their predictions are
  those of double distinctness.
- **No setoid does it (`DotSetoid.lean`, CI run 38697690966).** The
  failure is not in the choice of relation. For any books, volumes and
  texts, *some* equivalence relation's pairwise-distinctness numerals
  agree with double distinctness, for every number and predicate,
  exactly when "same volume or same text" is transitive on those books
  (`exists_setoid_iff`). The only candidate is that relation. So in the
  library above, two copies of *Crime and Punishment* with one bound
  next to *Notes from Underground*, no setoid works (`no_setoid`). Every
  equivalence relation on those three books miscounts "picked up and
  mastered two books" for some choice of what John picked up and
  mastered (`library_counts`). Their n. 4 accepts such libraries,
  following Asher and Gotham. Under that view, their remark (p. 135)
  that "as long as it is an equivalence relation, it would do" cannot
  be met, and the counting in their (47) cannot come from a setoid.
  Gotham (2017, (11), (14)) states the reading with two relations,
  PHYS and INFO, each transitive and symmetric, and never makes their
  union an equivalence. The theorem says the two cannot be traded for
  one.

What this phase does not show:
- A handful of problems from the literature. It shows the encodings can
  differ, and where. It does not measure how often this happens in
  text.
- Only P, P+ and M are stated. W is P here: nothing in these problems is
  intensional.
- The problems are stated by hand, not produced by the pipeline, which
  has no dot types.
- Counting under both criteria at once ("John picked up and mastered two
  books") is not stated. How that sentence counts is itself debated.

## Phase 5: two-place verbs and selectional restrictions (`Relational.lean`, `Selection.lean`, CI run 38693145097)

**Two-place verbs (`Relational.lean`).** The fragment so far has
one-place verbs only, so "every student read some book" is not in it.
`Relational.lean` adds variables, two-place verbs (`rel`), identity
(`eq`), and quantifiers whose restrictor and scope are formulas that
bind a variable. Quantifiers therefore nest, and both scopings of
"every student read some book" are formulas. All the earlier results
hold in the larger fragment:

- `validR_iff`: injective embeddings, the same valid entailments (as
  `valid_iff`).
- `validRI_iff`: counting individuals, the same valid entailments with
  no condition (as `validI_iff`).
- `agreeR_iff_kernel`: nouns counting by identity criteria agree with
  nouns as predicates, under every interpretation of the verbs and
  relations, exactly when each criterion is the individuals' identity
  (as `CModel.agree_iff_kernel`).
- `Formula.toForm_eval`: the old fragment sits inside the new one, with
  the same truth values in every encoding.
- `pvalid_scope`, `tvalid_scope`: one worked example. "Some book was
  read by every student" entails "every student read some book", with
  nouns as predicates and, by `validRI_iff`, with nouns as types.

The proofs need nothing new. A quantifier over a noun's type binds its
variable to an individual, the image of the element, and the
determiner transfer lemmas hold for any restrictor and scope. Each
encoding is an interpretation (`Interp`) of the quantifiers, nouns,
verbs, relations and names, and one evaluation function serves them
all. Two interpretations that agree pointwise make every formula true
together (`Interp.Agree.eval`), so each equivalence reduces to one
agreement lemma per determiner.

**Selectional restrictions (`Selection.lean`).** Chatzikyriakidis & Luo
(2017: 49) count selectional restrictions for nouns as types:
"#the television ate the cake" is a type error. That is a claim about
which sentences are well formed, not which entailments are valid, so it
is tested by comparing typing judgements. A lexicon (`Sig`) gives each
noun, verb argument and name a type, with subtyping. `WT` is
well-typedness: each verb and relation is applied to terms whose types
are subtypes of its argument types.

- **Well-formedness sees only fit (`wt_iff_of_sameFit`).** Two lexicons
  whose nouns' and names' types fit the same argument positions make
  exactly the same sentences well formed. Well-formedness never sees a
  noun's type, only which argument types it falls under (its
  profile).
- **Sorted predicates suffice (`wt_sorts_iff`).** For any lexicon `S`,
  the many-sorted lexicon `S.sorts` has one sort per profile, and nouns
  are predicates over their sort, not types of their own. It accepts
  exactly the sentences `S` accepts. This is Retoré's (2013) option of
  "a small ontology" of sorts (Asher's position), against option (4), a
  type per noun (Luo's). For well-formedness the two coincide, given
  the right sorts.
- **On well-typed sentences, typing changes no truth value
  (`domain_irrelevance`).** In a model that respects the types, a
  well-typed formula is true or false whatever the verbs and relations
  do outside their argument types. So MTT's verbs, typed on their
  domains, and predicates of all individuals that extend them make the
  same well-typed sentences true. The proof needs conservative
  quantifiers, ones that look only at the noun's members. Typed
  quantifiers are conservative by construction (`tII_conservative`),
  and the corpus's determiners are too, by the equivalence
  (`pI_conservative`).
- **The difference is the ill-typed sentences.** In the example lexicon
  (`eSig`), "some table talks" is ill typed (`not_wt_table_talks`), and
  so it is in the sorted lexicon (`not_wt_sorts_table_talks`). With
  nouns as predicates over one domain it is well formed and contingent
  (`table_talks_contingent`). "Some man falls" is well typed by
  subtyping (`wt_man_falls`).

So selectional restrictions separate MTT from one-domain predicates.
They do not separate it from many-sorted predicates, which type the
verbs' arguments the same way. As with dependent types in Section 3,
the advantage is owed to the type structure around the nouns, not to
nouns being types.

What this phase does not show:
- `isA` and identity are checked for scope only. "`t` is an `n`" is well
  formed for any typed `t`, as Retoré's recognising predicates are
  defined on the top sort. A stricter rule would make fewer sentences
  well formed in both lexicons alike.
- No coercions. Copredication ("picked up and mastered the book") needs
  them, or dot types, to be well typed at all. Phase 4 states those
  problems by hand. The comparison of coercion systems (Asher 2011;
  Retoré 2013; Luo's coercive subtyping) is not made.
- It is about the fragment, not FraCaS. No FraCaS problem is typed
  here, and FraCaS is not built to test anomaly.
- The number of sorts `S.sorts` needs is the number of distinct
  profiles. Nothing here bounds it for a real lexicon.

## The translation theorem (`Translation.lean`, CI run 38703463185)

The earlier results each reduce one claimed advantage of nouns as types.
This one covers the case they left open: nouns that count by their own
identity criteria (Chatzikyriakidis & Luo 2018), where nouns as
predicates over the individuals do differ (`Characterization.lean`).
The predicate accounts of such counting (Gotham 2017; Asher 2011) keep
nouns as predicates but enrich the model: the domain contains the things
counted, such as passenger journeys or composite books, and there are
relations of individuation to count by.

- **Source.** Nouns as types with identity criteria (`CModel`, `cI`),
  over the two-place fragment of `Relational.lean`.
- **Target.** Nouns as predicates with criteria (`PCModel`, `pcI`):
  - one finite domain;
  - nouns, verbs and relations as predicates of it;
  - a relation `same` of being one individual, which they respect;
  - a criterion per noun, which its determiners count by.
- **The translation (`tr`)** is word by word. Every word and
  construction goes to itself, except identity ("`t` is `u`"), which
  goes to `same`.

**`validC_iff`**: an entailment is valid in the source exactly when its
translation is valid in the target. Two model constructions prove it:

- `toPC`: a typed model becomes a predicate model. Its domain is the
  individuals plus one object for each element of each noun's type,
  each object standing for its individual (`toPC_eval`).
- `PCModel.quotC`: a predicate model becomes a typed model. Its
  individuals are `same`-classes and its types are the nouns' members
  (`quot_eval`).

So in this fragment nouns as types, even with identity criteria, are
inferentially a notational variant of nouns as predicates. What the
predicate side needs is ontology: a domain that contains what is
counted, and an identity relation to say when two of those things are
one individual. Together with the earlier results:

| claimed advantage of nouns as types | what delivers it | where |
|---|---|---|
| quantifiers and counting | nothing: equivalent when counting individuals | `validI_iff`, `validRI_iff` |
| identity criteria in counting | criteria over a richer domain, with predicates | `validC_iff` |
| the verb chooses the criterion (C&L 2018, (43)-(45), (48)-(54)) | nothing: it carries over to predicates | | `validV_iff` |
| anaphora (Section 3) | dependent types, with predicates | Phase 1b (D) |
| selectional restrictions | sorts, with predicates | `wt_sorts_iff` |
| copredicated counting | two criteria, with predicates (Gotham); not one setoid | `validM_iff`, `exists_setoid_iff` |

**Several criteria per noun (`TranslationMulti.lean`, CI run 38776792804).**
Copredication counts by two criteria at once, and `DotSetoid.lean` shows
no single criterion does it. So each noun may have a nonempty family of
criteria (`MCModel`, `MPCModel`).

- **How counting works (`countF`).** The `P`s are as many as the
  largest set of `P`s pairwise distinct under every criterion. With
  two criteria, that is the size of a largest matching between volumes
  and texts, each book an edge.
- **Numerals are double distinctness.** With two criteria, "at least
  `n`" is double distinctness (`le_countF_bool_iff`): Gotham's
  non-compressibility by PHYS and by INFO, and Chatzikyriakidis & Luo's
  `Three` over their dot-setoid. "At most `n`" is the negation of "at
  least `n + 1`".
- **The other determiners.** "Exactly" and "most" count by the same
  function, as in Gotham (2014, §3.2, pp. 64-67; his (24) for "most").
  "Both" and "neither" do too, which is our addition to his treatment:
  we found no entry for them there, and have not checked the wider
  literature.
- **The theorem.** `validM_iff`: with families of criteria, nouns as
  types and the word-by-word translation into nouns as predicates
  validate the same entailments. The constructions are those of
  `Translation.lean` (`toPCM`, `MPCModel.quotM`). Each noun needs at
  least one criterion. With none, a count would count a type's
  elements, which `toPCM`'s domain does not preserve.

What it does not show:
- `Translation.lean` gives each noun one criterion. `TranslationMulti.lean`
  lifts that (below).
- The lexicon must be finite (`Fintype Noun`), so that `toPC`'s domain
  is finite.
- It is about validity in the fragment. It says nothing about which
  encoding is easier to compute with, where Phase 2 found types cost
  the generic prover, or about intensional adjectives (Phase 1a).
- The target's domain is built from the source's types, as Gotham's
  composite objects are built from their parts. A reader who objects to
  that ontology objects to the predicate accounts themselves, not to
  this construction.

## Two arguments about adjectives (`Modifiers.lean`, CI run 38790801238)

**"Heavy book" (Chatzikyriakidis & Luo 2017, pp. 47-48).** Their
argument against nouns as predicates once sorts such as `Phy` and `Info`
exist: with `book : Phy • Info → t` and `heavy : (Phy → t) → (Phy → t)`,
`heavy(book)` needs `Phy ≤ Phy • Info` by contravariance, "the wrong
direction". They extend it to Dependent Type Semantics (p. 51).

The argument applies the adjective to the noun *predicate*. A sorted
encoding can apply it to the noun's *variable*: "every heavy book" binds
a variable of the noun's sort and says `heavy` of it, as MTT's own
`Σx : Book. heavy(x)` does. What that needs is `Phy • Info ≤ Phy`, the
right direction, which MTT assumes too.

- `wt_heavy_book`: in their lexicon (`Book ≤ Phy • Info`, `Phy • Info ≤
  Phy`, `Phy • Info ≤ Info`), "John picked up and mastered every heavy
  book" is well typed.
- `wt_sorts_heavy_book`: so it is with nouns as predicates over sorts
  (`wt_sorts_iff`).
- `not_phy_le_dot`, `not_sorts_phy_le_dot`: `Phy ≤ Phy • Info` fails in
  both lexicons, and neither needs it. `sorts_dot_le_phy`: the
  direction that is used holds.

So the argument holds against one design, adjectives typed as modifiers
of `Phy`-predicates. It does not hold against sorted predicates as such.

**Subsectivity (FraCaS 29).** Phase 3 found that 29 ("every
commissioner is a leading businessman ⇒ every commissioner is a
businessman") is the one modified-noun problem where nouns as types
supply the needed fact and predicates need a postulate.

- `validSub_iff` proves the two are the same stipulation in two places.
  Counting individuals, an entailment is valid over typed models whose
  modified nouns have a coercion into their nouns (`Coercive`, MTT's
  first projection out of `Σx : N. a(x)`) exactly when it is valid over
  predicate models with the subsectivity postulate (`Subsective`).
- 29 is valid on both sides with the stipulation (`fracas29_P`,
  `fracas29_T`).
- It fails on both sides without it (`fracas29_not_P`,
  `fracas29_not_T`). Types get subsectivity by choosing the Σ-type for
  "leading businessman", the same lexical decision as the postulate
  that "leading" is subsective.

The modified noun is its own word here, so the predicate side's
"leading businessman" need not depend only on the extension of
"businessman". With an extensional modifier, coextensive nouns get
coextensive modified nouns, which is Phase 1a's problem 215 and is not
claimed here.

## The verb chooses the criterion (`VerbCriteria.lean`, CI run 38798780646)

The translation theorems above model "book counted physically" and "book
counted informationally" as two noun senses, as Chatzikyriakidis & Luo's
(41)-(42) are two setoids. Their account has one lexical entry. "The
identity criterion of the object CN ... is determined by the domain of
the predicate" ((43)-(45)), and adjectives have a say too ((48)-(54)).
`VerbCriteria.lean` formalizes that.

- **The lexicon (`AspLex`)** gives each verb's and relation's arguments
  an aspect (Phy, Info, ...), the domain of the predicate.
- **Labelling (`labelQ`)** marks each quantifier with the aspects at
  which its variable is used in the restrictor or the scope. C&L give
  no general rule ("a little bit more complicated", p. 136). This one
  is our reconstruction, and it gives each of their examples (37),
  (38), (36), (48) and (55).
- **Models.** A typed model (`VModel`) has one type per noun and one
  criterion per aspect. A predicate model (`VPModel`) has one predicate
  per noun and one criterion per aspect, as Gotham's PHYS and INFO. A
  quantifier counts by the criteria of its label's aspects (`countV`),
  or by the noun's default criterion when it has none.
- **`validV_iff`**: with the verb choosing the criterion, an entailment
  is valid with nouns as types exactly when its word-by-word translation
  is valid with nouns as predicates.
- **Gotham's (122) (`gotham122_V`, `gotham122_VP`)**: "John picked up
  and mastered three books ⇒ John picked up three books" is valid.
  `labelQ_p122` and `labelQ_h122` show the premise counted both ways
  and the conclusion physically. With one lexical entry both
  quantifiers count the same books, so the entailment follows
  (`VModel.countV_anti`: more criteria count fewer). With two noun
  senses as unrelated nouns, as in `TranslationMulti.lean`, it would
  not.

## The arguments for nouns as types, checked

Every argument for nouns as types in Luo (2012) and Chatzikyriakidis &
Luo (2017, 2018) that concerns which entailments are valid or which
sentences are well formed:

| argument | holds against | fails against | where |
|---|---|---|---|
| identity criteria in counting (Luo 2012; passengers) | one-domain predicates counting individuals | predicates over a richer domain with criteria | `validC_iff`, `Characterization.lean` |
| copredicated counting (C&L 2015, 2018) | one-domain predicates | predicates with two criteria (Gotham); and C&L's own single setoid fails | `validM_iff`, `no_setoid` |
| selectional restrictions (C&L 2017, p. 49) | one-domain predicates | sorted predicates | `wt_sorts_iff` |
| "heavy book" (C&L 2017, pp. 47-48, 51) | adjectives as modifiers of `Phy`-predicates | sorted predicates, adjective said of the variable | `wt_sorts_heavy_book` |
| subsective adjectives (FraCaS 29) | predicates without a postulate | predicates with the subsectivity postulate | `validSub_iff` |
| anaphora (Section 3) | predicates without dependent types | predicates with dependent types (DTS) | Phase 1b, D |
| quantifiers and counting individuals | nothing | | `validI_iff`, `validRI_iff` |

Two more rows, with their own sections below:

- **The "both" view needs undecidable type checking (C&L 2017, p. 51).**
  It holds against the rule (*) "x : Man iff man(x)" inside a type
  theory. It fails against two encodings with decidable type checking,
  related by theorems about their models (`check_iff`, `both_shadow`,
  `both_lift`).
- **"Competent" (FraCaS 215).** It holds against extensional
  adjectives, with types or predicates alike. It fails against
  noun-relative adjectives, with types or predicates alike
  (`fracas215_ext_P`, `fracas215_ext_T`, `fracas215_not_P`,
  `fracas215_not_T`).

What remains outside is the undecidability claim itself, that (*) as a
typing rule makes type checking as hard as validity. That is C&L's
claim, and not checked here.

## The equivalence, proof-theoretically (`Constructive.lean`, CI run 38804770603)

Every comparison above is by validity over finite models, with classical
logic for counting. For Modern Type Theories, entailment is derivability
in an intuitionistic type theory. `Constructive.lean` compares the
encodings on that ground.

- **Contexts, not models.** A typed context (`TCtx`) is any type of
  individuals, any type for each noun with an embedding, and any
  predicates and relations. A predicate context (`PCtx`) likewise.
  Nothing is finite or decidable. An entailment is derivable when it
  holds in every context (`ProvT`, `ProvP`). A proof of that is a
  derivation from the context's variables.
- **Counting without decidability.** "At least `k` `N`s are `P`" is a
  list of `k` elements of `N`'s type, each `P`, with pairwise distinct
  individuals (`AtLeastE`). "At most" and "exactly" are built from it.
  "Most" and "more ... than" compare two counts and are not included.
- **`provT_iff`.** Every, some, no, at least, at most and exactly `k`,
  one- and two-place verbs, identity, connectives and nested quantifiers
  derive the same entailments with nouns as types and with nouns as
  predicates.
- **No axioms.** Lean reports that `provT_iff` depends on no axioms at
  all: not classical choice, not propositional or function
  extensionality. A `#guard_msgs` check fails the build if that changes.
  So it does not depend on classical model theory. The proof is in
  Lean's type theory, not Luo's MTT, and has not been carried over.

## Type checking stays decidable (`TypeCheck.lean`, CI run 38802195701)

Chatzikyriakidis & Luo (2017, p. 51) object to using a noun both as a
type and as a predicate (Retoré 2013). It needs (*) "x : Man if and only
if man(x) is true", which "cannot simply [be] stipulate[d]": as a rule
of the type theory it would make typing depend on the truth of
propositions.

- **`check`, `check_iff`, `wtDecidable`.** Well-typedness in the
  fragment is decided by a program that reads only the formula, the
  context, and the lexicon's types and subtyping. It is proved to agree
  with `WT`. No model and no truth of any proposition is consulted.
- **`wtSortsDecidable`.** The same program decides well-typedness in
  the sorted predicate lexicon, through `wt_sorts_iff`.
- **`both_shadow`, `both_lift`.** (*) holds between models, as a
  theorem. In a typed model's predicate reading, being an `n` is being
  in the image of `n`'s type. In a predicate model's typed reading,
  being in the image of `n`'s type is being an `n`. The validity
  theorems are proved from these, in the metatheory.
- **`heavy_book_checked`.** The checker accepts "John picked up and
  mastered every heavy book" by computation.

So the objection is right about (*) as a typing rule, and does not reach
this kind of "both": two encodings with decidable typing, related by
theorems about their models.

## "Competent": intensional or extensional, not types or predicates (`Modifiers.lean`, CI run 38802195701)

FraCaS 215: "All legal authorities are law lecturers. All law lecturers
are legal authorities. ⇒ All competent legal authorities are competent
law lecturers?" (gold unknown). Phase 1a found that extensional
predicates wrongly prove it, and types do not. Four encodings separate
the two questions. An adjective is extensional when coextensive nouns
give coextensive modified nouns (`ExtP`, `ExtT`).

| | extensional adjectives | noun-relative adjectives |
|---|---|---|
| nouns as types | valid, wrong (`fracas215_ext_T`) | not valid, right (`fracas215_not_T`) |
| nouns as predicates | valid, wrong (`fracas215_ext_P`) | not valid, right (`fracas215_not_P`) |

With extensional adjectives, types and predicates validate the same
entailments (`validSubExt_iff`), as they do without (`validSub_iff`).
So 215's verdict tracks extensionality, not types. MTT gets it right
because its adjectives are noun-relative (`competent : LegalAuthority
→ Prop`) and nothing makes them extensional. Intensional predicates
(Montague's adjectives as functions of properties, Phase 1a's W) get it
right for the same reason.

The cost runs the other way: generic provers find fewer proofs with
nouns as types (Phases 2 and 3).

## What a noun means, as far as inference can tell (`FullAbstraction.lean`, CI run 38809883869)

The equivalence and translation theorems compare two encodings. This
asks the question both point to: which part of a noun's interpretation
do the fragment's sentences see at all?

A noun is interpreted by a finite type, an embedding into the
individuals and an identity criterion (`NounI`). Its **counting units**
are the criterion's values; each covers the individuals its elements
embed to (`NounI.unit`). `NounI.units S` is how many units cover exactly
the set `S`.

- **`obsEq_iff` (full abstraction).** Two interpretations of a noun are
  indistinguishable (`ObsEq`: no formula of the two-place fragment, in
  any context, meaning any interpretation of the other nouns, the
  verbs, the relations and the names, tells them apart) exactly when
  they have the same counting units with the same multiplicities. One
  verb in the vocabulary is enough.
- **`obsEq_byInd_iff` (Montague, recovered).** For nouns that count
  individuals, two interpretations are indistinguishable exactly when
  their extensions agree.
- **How.** "Every", "some", "no" and "is an `N`" see only the extension.
  "Exactly `j` `N`s are `v`", with `v` free to mean any set `P`, sees how
  many units meet `P` (`count_meets`). Those counts determine the units
  (`eq_of_meets`): the units inside `S` are all units less those meeting
  its complement, and the units equal to `S` follow by strong induction
  on `S`.

So, as far as the fragment's inferences go, a count noun means a
multiset of nonempty sets of individuals. Nouns as types with criteria
and nouns as predicates with criteria are two ways of writing one down,
which is why the translation theorem holds. One person on three
journeys is three passenger units covering that person; two copies of
one novel, counted as texts, are one unit covering both.

The domain is finite, as in the other model-theoretic results. Nouns
with several criteria are in the next section.

## Full abstraction with several criteria (`FullAbstractionMulti.lean`, CI run 38814363115)

With a family of criteria (`TranslationMulti.lean`), the `P`s are as many
as the largest set of `P`s pairwise distinct under every criterion: with
volumes and texts, a largest matching.

- **`obsEqM_iff`.** Two interpretations of such a noun are
  indistinguishable by every formula in every context exactly when they
  give every set of individuals the same count. The counts fix the
  extension too. One verb is enough.
- **`not_single`: copredication is not one criterion in disguise.** Three
  books: `b0` and `b1` are two copies of one text, and `b1` and `b2` are
  two texts in one volume. Counted by volume and text at once, `b0` and
  `b1` are one book, `b1` and `b2` are one book, all three are two. No
  interpretation with one criterion (any type, embedding and criterion)
  is indistinguishable from this. With one criterion,
  `count (P ∪ Q) + count (P ∩ Q) ≤ count P + count Q`
  (`count_toM_submod`), and here `2 + 1 > 1 + 1`. `DotSetoid.lean` ruled
  out an equivalence relation on the books' own type; this rules out
  every single criterion, judged by sentences alone.
- **`criteria_hidden`.** The counts do not fix what each criterion does
  alone: two things at one individual, alike by one criterion and
  distinct by the other, are indistinguishable from one thing there.
  This is because every quantifier in this fragment counts by the whole
  family. With the verb choosing the criteria (`VerbCriteria.lean`), the
  separate criteria are visible by construction.

So with one criterion a noun means a multiset of units; with several it
means its counting function, which no single criterion need produce. No
simpler structure than the counting function is claimed.

## Full abstraction with plurals (`FullAbstractionPlural.lean`, CI run 38818866053)

The fragments above are singular. `PForm` adds plural variables, bound
separately from individual ones, and:

- "exactly `k` / at least `k` `N`s together are such that `φ`" (`coll`);
- "the `N`s are such that `φ`" (`the`);
- collective verbs ("gathered", "lifted the piano") of a plurality
  (`pverb`);
- "`t` is one of them" (`among`), which with the singular quantifiers
  gives distributive readings.

**A plurality of `N`s is a set of the noun's own things**, not of
individuals. A collective verb is true or false of the individuals they
embed to, and the plurality counts as as many `N`s as the criterion has
values on it (`NounI.pl`). This is the reading closest to nouns as types.
Three journeys by one person are a plurality of three passengers, of two
or of one, all covering that one person. So plural sentences could in
principle see more than singular ones: which sets of individuals the
noun's units can jointly cover, and with how many units.

- **`obsEqP_iff`.** They do not. Two interpretations of a noun are
  indistinguishable by every formula of the plural fragment in every
  context exactly when they have the same counting units, with the same
  multiplicities.
- **How.** A plurality of `k` things covering exactly `X` exists exactly
  when some `k` units each meet `X` and together cover it (`pl_iff_keys`).
  That is a fact about the units as a multiset (`pl_iff_m`), so equal
  units give equal pluralities. The other direction needs only singular
  sentences, as before.

So adding plurals and collective predication does not change what a
noun means for inference: still its multiset of units.

Not covered: cumulative and other polyadic plural readings beyond what
nesting `coll`, `among` and the singular quantifiers expresses; mass
nouns; nouns with several criteria in the plural fragment. The domain is
finite.

## Full abstraction in intensional contexts (`FullAbstractionIntensional.lean`, CI run 38827684833)

`IForm` adds possible worlds to the singular fragment:

- "necessarily `φ`" (`nec`), over an accessibility relation;
- "`t` believes that `φ`" (`believes`), over each individual's belief
  worlds. `t` can be a bound variable, so de re and de dicto readings
  come from scope;
- "`t` thinks that `φ`" (`thinks`), a hyperintensional attitude: a
  relation to the sentence itself, not to the set of worlds where it is
  true.

A context gives each noun an interpretation at each world (type,
embedding and criterion may all vary), verbs and relations at each
world, rigid names, and the accessibility relations. Worlds can be any
type.

- **`obsEqW_iff`.** Two world-indexed interpretations of a noun are
  indistinguishable by every formula, in every context, at every world,
  exactly when at every world they have the same counting units. So in
  intensional contexts a count noun means a function from worlds to
  multisets of units.
- **`obsEqW_byInd_iff`.** For nouns that count individuals,
  indistinguishable exactly when the extensions agree at every world:
  the noun means its Montague intension.
- **`believes_same`, `thinks_distinguishes`: hyperintensionality is in
  the attitude.** Possible-worlds belief cannot tell apart two nouns
  with the same interpretation at every world. The hyperintensional
  attitude can, but it sees which noun *symbol* the sentence uses: it
  separates two nouns with literally the same interpretation. So finer
  distinctions come from the attitude, whatever nouns denote. And since
  it does not look at interpretations, full abstraction is unchanged.

This follows the extensional proof world by world; no new combinatorics.
So intensionality, of this possible-worlds kind, is not where nouns as
types and nouns as predicates come apart either. Not covered: intensional
transitive verbs and adjectives that take a noun's intension as an
argument ("seek a unicorn", "alleged"), which need a decision about what
such an operator may see of a noun; varying domains; plurals or several
criteria together with worlds.

## Laws of counting (`CountingLaws.lean`, CI run 38832047031)

The sections above compare encodings. This one states what a count noun
with one criterion *is*, by laws on its counting function (how many of
its things are `P`, for each `P`), and treats the encodings as
representations of it.

- **`representation`, `units_unique`, `units_ofUnits`.** A function
  `f` is the counting function of some noun exactly when
  `f P = ∑_S u S · [S meets P]` for some `u`, and `u` (the noun's units)
  is unique. Such `f` are what combinatorics calls *coverage functions*,
  with `u` their W-coefficients. Chakrabarty & Huang (2012, "Testing
  coverage functions", ICALP, Thm 1.1) characterize coverage functions
  as those with nonnegative W-coefficients, so representation and
  uniqueness are known mathematics. The paper itself could not be opened
  from this environment; the statement was taken from its abstract and
  from search results, and must be checked before citing. What is new
  is the identification: count nouns with one criterion are exactly the
  integer coverage functions.
- **Two laws, stated only in terms of counts.** *Additive*:
  `count (P ∪ Q) + count (P ∩ Q) = count P + count Q`. *Single*: no
  individual counted more than once. `additive_iff`: additive exactly
  when the noun never merges individuals (things counted as one are one
  individual). `single_iff`: single exactly when it never splits one
  (things that are one individual count as one).
- **The typology.** The two laws are independent (`cells_inhabited`):

  | | never splits | splits |
  |---|---|---|
  | never merges | Montague nouns | passengers |
  | merges | copies counted as texts | anthologies counted as texts |

- **`montague_iff`, `montague_obsEq`.** The nouns obeying both laws are
  exactly those that count as their extension does, and so exactly
  those no sentence tells apart from counting individuals. This restates
  the characterization theorem as laws of counting: Luo's passengers and
  Gotham's books are the two ways to break them.
- **`count_submod`.** Every noun with one criterion obeys the weaker law
  `count (P ∪ Q) + count (P ∩ Q) ≤ count P + count Q`. Copredicated
  nouns can break it (`FullAbstractionMulti.not_single`). So the law
  separates one criterion from several, which makes it a prediction: a
  count noun whose counts break it must count by more than one
  criterion.

- **`noSplit_iff_disjoint`.** A noun never splits exactly when its
  units are pairwise disjoint. That is the condition Rothstein (2017,
  p. 109) places on counting contexts ("contextual disjointness is a
  condition on k") and the condition Landman (2020, §6.1.2, p. 165)
  places on count bases ("X is count iff base(X) is disjoint"). With
  `single_iff`, the law
  `count {x} ≤ 1` is their disjointness, made observable.

## Two criteria (`TwoCriteria.lean`, CI run 38840693113)

A copredicated noun counts things distinct by volume *and* by text.
Divide the texts into two groups `S` and the rest; counting a thing by
volume if its text is in `S`, by text otherwise, is a single criterion
(`mix`).

- **`count2_eq_min`.** The number of things distinct both ways is the
  least, over all such divisions, of the mixed count. Every mixture
  counts at least as many (`count2_le_mix`); some mixture counts exactly
  as many (`exists_mix_le`, König's theorem, proved from Mathlib's Hall
  theorem). `countF_eq_count2` ties this to `TranslationMulti`'s count.
- **`copredication_is_min`.** So a copredicated noun counts as the least
  of a family of nouns with one criterion each, same things and
  embedding. Each is an integer coverage function
  (`CountingLaws.representation`): **counting by two criteria is a
  minimum of coverage functions.** In Rothstein's terms each mixture is
  a counting context with disjoint atoms; double distinctness is not
  counting in any one context, but the least count over a family of
  them.
- The converse, that every minimum of coverage functions arises from
  two criteria, is false; see the next section.
- Whether "picked up and mastered three books" means `count2` (double
  distinctness) is disputed: Gotham (2017, 2022) says yes, Liebesman &
  Magidor (2017, 2026) say no, and Sutton (2024) says it depends on
  the context. The theorems say what each view predicts and are
  unaffected (`paper/A-literature.md`).

## Minima of coverage functions (`MinCoverage.lean`, CI run 38843325962)

- **`isMinCov_of_isCount2`.** Every counting function of a noun with two
  criteria is a minimum of integer coverage functions.
- **Two laws of counting by criteria** (proved for two criteria; the
  same arguments work for any family):
  - `count2_subadd`: `count (P ∪ Q) ≤ count P + count Q`;
  - `count2_pairwise`: if `P ∪ Q`, `Q ∪ R` and `P ∪ R` each have at most
    one thing counted, so does `P ∪ Q ∪ R` (two things distinct both
    ways lie together in one of the three).
- **The converse fails.**
  - `not_subadd_example`: with two individuals, the minimum of "units
    meeting {a}" and "units meeting {b}" is 0, 0 on the singletons and 1
    on both. Not subadditive.
  - `not_pairwise_example`: with three individuals, the minimum of three
    coverage functions (each a unit covering a pair and a unit covering
    the third individual) is 1 on every pair and 2 on all three. It is
    subadditive (`f3_subadd`), so the failure is not only subadditivity.

So the counting functions of nouns with two criteria lie strictly
between the coverage functions and the minima of coverage functions.

## The two laws are not sufficient (`OddCycle.lean`, CI run 38848341001)

- **A third law, `count2_cycle5` (`IsCount2.cycle5`).** Five
  individuals, each counted at least once, in a cycle where every two
  neighbours count at most one together: then some two non-neighbours
  also count at most one together. Proof: things that pairwise share a
  volume or a text share one volume or one text (`hub_of_pairwise`);
  each individual's things lie on the hubs of both its pairs, so
  consecutive hubs are equal or of different kinds, and around an odd
  cycle they cannot always alternate.
- **`two_laws_not_sufficient`.** Count, among five individuals in a
  cycle, the largest set with no two neighbours (`f5`). It is the
  minimum of five coverage functions (`f5_isMinCov`), subadditive
  (`f5_subadd`) and obeys the pairwise law (`f5_pairwise`), but breaks
  the odd-cycle law, so it is not counting by two criteria.

The law holds for odd cycles of every length (next section). When each
individual has one thing, `count2` is the independence number of the
line graph of a bipartite multigraph (volumes and texts), restricted to
the set counted. The odd-cycle laws then exclude odd holes, and the
claw law excludes claws. If the reported
characterization of line graphs of bipartite graphs (claw-, diamond- and
odd-hole-free; Harary & Holzmann 1974, not seen) holds, this gives an
exact characterization of that case (`paper/A-literature.md`, graph
theory entry). The general case remains open.

## The claw law and the odd-cycle laws of every length (`ForbiddenLaws.lean`, CI run 38860685948)

- **`count2_oddCycle`, `IsCount2.oddCycle`.** Take `2m + 1` individuals
  in a cycle, indexed by `ZMod (2m + 1)`, each counted at least once,
  every two neighbours counting at most one together. Then for some
  `i`, individuals `i` and `i + 2` count at most one together. If no
  two consecutive hubs were equal, their kinds would alternate, and
  after `2m + 1` steps back at the start a hub would have the opposite
  kind to itself. `count2_cycle5` is the case `m = 2`. Even cycles have
  no such law.
- **`count2_claw`, `IsCount2.claw`.** If `X` has something counted and
  counts at most one together with each of `Y`, `Z` and `W`, then two
  of `Y`, `Z`, `W` count at most one together. The three hubs pass
  through one thing of `X`, two hubs through one thing are equal or of
  different kinds (`hub_step`), and of three hubs two have the same
  kind.

Both hold when individuals own several things. In graph terms (one
thing per individual), the conflict graph has no induced claw and no
odd hole. That these laws, with pair determination and a diamond law, suffice
when each individual is one thing is proved in the next section.

## Laws that characterize counting by two criteria (`Count2Laws.lean`, CI run 38865573037)

With one thing per individual, write `pairLe f x y` for `f {x, y} ≤ 1`.

- **`isCount2Self_iff`.** `f` counts individuals by two criteria
  (`f = count2 c1 c2` on the individuals) exactly when it obeys five
  laws:
  - each individual counts one (`Singles`);
  - `f` is determined by pairs: `f P` is the largest set of `P`s no two
    of which are `pairLe` (`PairDet`, `pairCount`);
  - the claw law (`ClawLaw`);
  - the diamond law: the two middle individuals of a diamond are twins
    (`DiamondLaw`);
  - the odd-cycle laws of every length (`OddCycleLaw`).
- **How the converse goes (`union_of_two_general`).**
  - Merge twins (`twinSetoid`).
  - Lines are the common neighbours of two distinct related
    individuals (`IsLine`), and at most two pass through an individual
    (`three_lines`, the claw law).
  - Lines meeting at an individual are adjacent (`lineAdj`). An odd
    closed walk of lines gives an odd cycle of individuals. The
    odd-cycle law then yields either a contradiction or a backtrack,
    which shortens the walk by two (`shorten`, `no_odd`).
  - So the lines are two-colourable (Mathlib's
    `two_colorable_iff_forall_loop_even`), and "together on a line of
    colour `b`" gives the two criteria (`union_of_two`).
  - This does not use the unchecked Harary & Holzmann statement.
- **`claw_independent`, `fStar_not_isCount2`.** The independence number
  of a star with three leaves obeys every law but the claw law, so it
  is not counting by two criteria, with one thing per individual or
  several.

Not shown: whether the diamond and odd-cycle laws are independent of the
others. Not characterized: counting by two criteria when individuals
own several things.

A testable prediction built on `count_submod` and `not_single` is
drafted in `paper/A-prediction.md` (not run).

Landman (2020) has now been read for chs. 5-7 and §11.3, with page
citations in `paper/A-literature.md`. Landman (2011a, 2016) have not
been read directly.

The main theorems (`obsEq_iff`, `obsEqM_iff`, `not_single`,
`obsEqP_iff`, `obsEqW_iff`, `obsEqW_byInd_iff`, `representation`, `montague_obsEq`, `count2_eq_min`, `copredication_is_min`, `isMinCov_of_isCount2`, `not_pairwise_example`, `count2_cycle5`, `two_laws_not_sufficient`, `IsCount2.claw`, `IsCount2.oddCycle`, `isCount2Self_iff`, `claw_independent`) carry `#guard_msgs` checks that they depend only on
`propext`, `Classical.choice` and `Quot.sound`, so the build fails if a
`sorry` gets in.

## Phases

- **1a**: Section 5 (adjectives), all four encodings.
- **1b**: Section 3 (anaphora): F against M.
- **2**: every problem the pipeline reaches, its own claims with nouns as types.
- **Equivalence theorem**: over a fragment, nouns as types with injective embeddings and nouns as predicates validate the same entailments; without injectivity they do not (`Equivalence.lean`).
- **3**: the 8 modified-noun problems the audit found, in F, P, W and M (`gen_modified.py`, `Modified.lean`, `ModifiedCommitments.lean`).
- **4**: individuation and copredication, beyond FraCaS: problems from the literature in P, P+ and M, for every number, the equivalence theorem without injectivity, and four checks of published claims (`Copredication.lean`, `Counting.lean`, `Criteria.lean`).
- **5**: two-place verbs (the equivalence and characterization for nested quantifiers and relations) and selectional restrictions (well-formedness depends only on which argument types each noun fits) (`Relational.lean`, `Selection.lean`).
- **The verb chooses the criterion**: one lexical entry per noun, each quantifier counting by the aspects its variable is used at, and the translation theorem for it (`VerbCriteria.lean`).
- **Full abstraction**: two interpretations of a noun are indistinguishable by every sentence in every context iff they have the same counting units; for nouns counting individuals, iff their extensions agree (`FullAbstraction.lean`). With several criteria, iff they have the same counts, and some copredicated nouns count as no single criterion can (`FullAbstractionMulti.lean`). With plurals and collective predication, still iff the same units (`FullAbstractionPlural.lean`). In intensional contexts (necessity, belief, and a hyperintensional attitude), iff the same units at every world (`FullAbstractionIntensional.lean`).
- **Characterization**: with one thing per individual, five laws characterize counting by two criteria; the claw law is independent (`Count2Laws.lean`).
- **Claw and odd-cycle laws of every length**: two more laws of counting by two criteria (`ForbiddenLaws.lean`).
- **Odd-cycle law**: subadditivity and the pairwise law are not sufficient; a third law, about odd cycles, separates a minimum of coverage functions that obeys both from counting by two criteria (`OddCycle.lean`).
- **Minima of coverage functions**: not every one is counting by two criteria; two laws (subadditivity, pairwise determination of "at most one") separate them (`MinCoverage.lean`).
- **Two criteria**: counting by two criteria is the least of the mixed single-criterion counts (König's theorem, via Hall), so a minimum of coverage functions (`TwoCriteria.lean`); disjointness of counted atoms (Rothstein, Landman) is the never-splits law (`CountingLaws.noSplit_iff_disjoint`).
- **Laws of counting**: count nouns with one criterion are exactly the integer coverage functions; two laws on counts (additive, single) match never merging and never splitting, give a typology of four kinds of noun, and pick out Montague nouns; a third (submodularity) separates one criterion from several (`CountingLaws.lean`).
- **Proof-theoretic equivalence**: derivability over arbitrary contexts, with no axioms (`Constructive.lean`).
- **Type checking and 215**: decidable type checking for the fragment, with (*) as a theorem about models (`TypeCheck.lean`); FraCaS 215 tracks extensionality, not types (`Modifiers.lean`).
- **Adjectives**: the "heavy book" argument and subsectivity (`Modifiers.lean`), and the table of arguments checked.
- **Translation theorem with several criteria per noun**, covering copredication (`TranslationMulti.lean`).
- **Translation theorem**: nouns as types with identity criteria and nouns as predicates over a domain with an identity relation and criteria validate the same entailments, by a word-by-word translation (`Translation.lean`).
- **Lexical-premise audit** of the hand-written corpus, all 342 problems: which premises the formalization supplies, and which of them nouns-as-types would supply instead (`LeanNLSemantics/FraCaS/LEXICAL_AUDIT.md`).

These are development-set problems, as everywhere in this project.

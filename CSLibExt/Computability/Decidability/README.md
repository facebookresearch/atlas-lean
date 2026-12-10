/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

# Decidability

Decidable, recognizable and co-recognizable predicates, defined by Mathlib's bundled
multi-stack machines (`Turing.FinTM2`), and their transfer to Mathlib's `ComputablePred` and
`REPred` through the Turing–Kleene equivalence in
`MathlibExt/Computability/TuringMachine/Recursive/`.

- `Basic.lean`: `TM2Decidable`, `TM2Recognizable`, `TM2CoRecognizable` (namespace
  `Cslib.Decidability`); the bridges `tm2Decidable_iff_computablePred` and
  `tm2Recognizable_iff_rePred`; Post's theorem
  `tm2Decidable_iff_tm2Recognizable_and_tm2CoRecognizable`.
- `Undecidable.lean`: the halting problem (`not_tm2Decidable_halting`,
  `tm2Recognizable_halting`, `not_tm2CoRecognizable_halting`), a `FinTM2` with an
  undecidable halting set (`exists_not_tm2Decidable_tm2HaltsOn`), Rice's theorem
  (`rice_tm2`), and mapping reductions: Mathlib's `ManyOneReducible` characterized by
  `FinTM2`-computed reductions (`manyOneReducible_iff_exists_tm2`), with transfer of
  decidability and recognizability.
- `PCP.lean`: the Post correspondence problem and its modified form (namespace
  `Cslib.Decidability.Post`); the classical reduction `toPCP` with
  `mpcp_iff_pcp_toPCP` on instances whose dominoes have nonempty words (a counterexample in
  the tests shows the hypothesis is needed), the computable many-one reduction
  `manyOneReducible_mpcp_pcp`, and recognizability of PCP (`rePred_pcp`,
  `tm2Recognizable_pcp`).
- `PCPUnary.lean`: PCP over an alphabet with at most one letter is decidable
  (`pcp_iff_of_subsingleton`, `tm2Decidable_pcp_of_subsingleton`).
- `Closure.lean`: decidable predicates are closed under `∧`, `∨` (and `¬`, in `Basic.lean`),
  recognizable predicates under `∧` and `∨`; as Mathlib `Language`s, both classes are closed
  under concatenation `*` and Kleene star `∗` (`TM2Decidable.mul`, `TM2Decidable.kstar`,
  `TM2Recognizable.mul`, `TM2Recognizable.kstar`). Recognizers are dovetailed through the
  generic `REPred.exists_mem` and `REPred.forall_mem` in `MathlibExt/Computability/RE.lean`
  (step-bounded simulation with `evaln`). Recognizable languages are also closed under alphabet
  maps (`TM2Recognizable.map`, via the unbounded `REPred.exists`).
- `RiceApplications.lean`: emptiness of codes (`EmptyCode`) is co-recognizable but not
  recognizable, hence undecidable; equivalence of codes as languages (`EqCode`, equal halting
  sets) is neither recognizable nor co-recognizable.
- `ContextFree.lean`: emptiness of encoded context-free grammars (`Cslib.Language.EncodedCFG`):
  the generating nonterminals by bounded iteration (`EncodedCFG.generating`), the test
  `EncodedCFG.isEmptyB` with `EncodedCFG.isEmptyB_iff`, a `Decidable (g.language = 0)` instance,
  and computability (`EncodedCFG.computablePred_language_eq_zero`); Sipser's E_CFG, Theorem 4.8,
  for multi-stack machines (`EncodedCFG.tm2Decidable_language_eq_zero`). Membership for arbitrary
  encoded grammars by a fixed point over items `(A, i, j)` (`EncodedCFG.memLanguageB_iff`), giving
  Sipser's A_CFG, Theorem 4.7 (`EncodedCFG.tm2Decidable_mem_language`). Infiniteness
  (INFINITE_CFG) by the words of length between the pumping bound and twice it
  (`EncodedCFG.infiniteB_iff`, `EncodedCFG.tm2Decidable_language_infinite`).
- `Reductions.lean`: Rice's theorem in Sipser's form (`not_tm2Decidable_of_nontrivial`,
  `not_tm2Decidable_language`), A_TM ≤ HALT_TM (`manyOneReducible_accepts_halts`), and
  undecidability of regular halting sets (`RegularDomainCode`, a domain analogue of
  REGULAR_TM, via `manyOneReducible_halts_regularDomain`), with the unary squares shown
  non-regular by the pumping lemma.
- `Totality.lean`: totality of codes (`TotalCode`, halting on every input) is neither
  recognizable nor co-recognizable: halting and non-halting on `0` both reduce to it, the latter
  through the parametrized s-m-n theorem `MetaMathlibExt.exists_computable_code`.
- `Finiteness.lean`: finiteness of the domain of a code (`FiniteCode`) is neither recognizable
  nor co-recognizable, by step-bounded reductions from halting and non-halting on `0`.
- `RiceShapiro.lean`: the Rice–Shapiro theorem. In a class of partial functions with a
  recognizable index set, partial recursive extensions of partial recursive members are members
  (`rice_shapiro_mono`), and each partial recursive member has a finite partial recursive
  subfunction in the class (`rice_shapiro_finite`). Effective form: the index set is recognizable
  iff the partial recursive members of the class are exactly the extensions of a recognizable set
  of finite function graphs (`tm2Recognizable_iff_exists_basis`).
- `Minimal.lean`: minimal codes (`MinimalCode`, no code with a shorter binary description
  `descLength` has the same language) are unbounded but not recognizable, by the recursion
  theorem (Sipser, Theorem 6.7).
- `Enumerators.lean`: a language is recognizable iff a computable enumerator `ℕ → Option α`
  prints exactly its elements (`tm2Recognizable_iff_exists_enumerator`, Sipser, Theorem 3.21).
- `TM0Halting.lean`: the halting problem for Mathlib's single-tape machines (`TM0HaltsOn`) is
  undecidable, for a machine with a finite alphabet and a finite support
  (`exists_not_tm2Decidable_tm0HaltsOn`). The machine is the `TM2 → TM1 → TM0` emulation of an
  undecidable `FinTM2` (`MathlibExt/Computability/TuringMachine/Translation/TM2ToTM0.lean`).
- `PrimrecList.lean`: list helpers shared by `Regular.lean` and `ContextFree.lean`: membership
  and duplicate removal for lists of numbers, a bounded closure lemma for monotone list rounds
  (`iterate_closed`), primitive recursiveness of `List.all`, `List.any` and `List.filter` with a
  parameter-dependent test, and `computablePred_of_primrec_bool`.
- `ContextFreeRegular.lean`: emptiness of `L(g) ∩ L(D)` for an encoded grammar and an encoded
  DFA, by a fixed point over items `(A, p, q)` (`EncodedCFG.interEmptyB_iff`,
  `EncodedCFG.tm2Decidable_inter_eq_zero`), and inclusion `L(g) ⊆ L(D)` through the complement
  DFA (`EncodedDFA.compl`, `EncodedCFG.subsetB_iff`, `EncodedCFG.tm2Decidable_language_le`).
- `Regular.lean`: executable decision procedures for Mathlib `DFA`s over finite alphabets and
  state types: reachable states as a finite least fixed point (`DFA.mem_reachable_iff`),
  emptiness (`DFA.isEmptyB_iff`), universality (`DFA.isUnivB_iff`) and equivalence through the
  symmetric-difference product (`DFA.equivB_iff`); Sipser's E_DFA and EQ_DFA. For DFAs as data
  (`Cslib.Automata.EncodedDFA`, in `Automata/DA/EncodedDFA.lean`), primitive recursive tests give
  Sipser's Theorems 4.1, 4.4 and 4.5 for multi-stack machines
  (`EncodedDFA.tm2Decidable_mem_language`, `EncodedDFA.tm2Decidable_language_eq_zero`,
  `EncodedDFA.tm2Decidable_language_eq`), and universality and infiniteness
  (`EncodedDFA.tm2Decidable_language_eq_top`, `EncodedDFA.tm2Decidable_language_infinite`).
  For NFAs with ε-moves as data (`Cslib.Automata.EncodedNFA`, in `Automata/NA/EncodedNFA.lean`,
  run by sets of states with ε-closures; every finite `εNFA` has an encoding), Sipser's Theorem
  4.2 (`EncodedNFA.tm2Decidable_mem_language`) and emptiness E_NFA
  (`EncodedNFA.tm2Decidable_language_eq_zero`).
- `StringRewriting.lean`: string rewriting systems (`Step`, `Derives`) and the (directed)
  reachability problem `SR`, with the classical reduction to MPCP (`sr_iff_mpcp_toMPCP`); on rules
  with nonempty sides reachability many-one reduces to MPCP and PCP (`manyOneReducible_sr_pcp`).
  `ThueWP` is the word problem of the Thue system of the rules (equivalence under their
  symmetric closure).
- `RegularExpression.lean`: regular expressions as data (`Cslib.Language.EncodedRegex`, a list of
  nodes with node-index arguments and the last node as root; arguments that are not earlier nodes,
  and the empty list, read as `0`; `EncodedRegex.toRegex_flatten` encodes every Mathlib
  `RegularExpression`), their grammars (`EncodedRegex.language_toGrammar`), and Sipser's Theorem
  4.3, A_REX, through the A_CFG decider (`EncodedRegex.tm2Decidable_mem_matches`); emptiness
  E_REX through the E_CFG decider (`EncodedRegex.tm2Decidable_matches_eq_zero`); infiniteness
  by a structural pass computing, per node, whether the language is nonempty, has a nonempty
  word, and is infinite (`EncodedRegex.flagsOK_flags`,
  `EncodedRegex.tm2Decidable_matches_infinite`); inclusion in an encoded DFA's language
  through the CFG ⊆ DFA decider (`EncodedRegex.tm2Decidable_matches_le`).
- `RegularExpressionEquiv.lean`: equivalence of regular expressions, EQ_REX, over a finite
  alphabet (`EncodedRegex.eqB_iff`, `EncodedRegex.tm2Decidable_matches_eq`), by bounded search
  with the A_REX decider on all words shorter than `2 ^ (m + n)`, where `m` and `n` count the
  states of the compact Thompson automata (`EncodedRegex.numThompsonStates`, one pass over the
  nodes). The bound comes from the subset construction and the product DFA
  (`Thompson.matches'_eq_iff_forall_length_lt`); no DFA is built, and the bound is doubly
  exponential in the size of an encoding with shared subterms.
- `CFGUndecidable.lean`: PCP many-one reduces to nonemptiness of the intersection of two
  context-free languages (`manyOneReducible_pcp_inter`), through the top and bottom grammars
  `S → wᵢ S i | wᵢ i` of an instance, as encoded grammars.
- `PCPAmbiguity.lean`: PCP many-one reduces to ambiguity of context-free grammars
  (`manyOneReducible_pcp_isAmbiguous`), through the grammar `S → A | B` over the top and bottom
  grammars, whose leftmost derivations below `A` and `B` are determined by their words.
- `PCPUndecidable.lean`: a finite rewriting system simulates a single-tape machine
  (`TMRewriting.rules`, `tm0HaltsOn_iff_derives`), so reachability for string rewriting, MPCP
  and PCP are undecidable over finite alphabets (`exists_not_tm2Decidable_sr`,
  `exists_not_tm2Decidable_mpcp`, `exists_not_tm2Decidable_pcp`). The rules keep a single
  control symbol and are confluent on such words, so a fixed finite Thue system has an
  undecidable word problem (Post–Markov, `exists_not_tm2Decidable_eqvGen`), and so does the uniform
  problem (`exists_not_tm2Decidable_thueWP`).
- `PCPApplications.lean`: with PCP undecidable, `OVERLAP_CFG`, disjointness, `AMBIG_CFG`,
  `ALL_CFG`, `EQ_CFG` and inclusion of context-free languages are undecidable
  (`exists_not_tm2Decidable_overlap`, `exists_not_tm2Decidable_disjoint`,
  `exists_not_tm2Decidable_isAmbiguous`, `exists_not_tm2Decidable_univ`,
  `exists_not_tm2Decidable_language_eq`, `exists_not_tm2Decidable_language_le`).
- `CFGRecognizability.lean`: the complement of PCP is not recognizable (Post's theorem), so
  disjointness of context-free languages is not recognizable while `OVERLAP_CFG` is, and
  `ALL_CFG`, `EQ_CFG` and inclusion are co-recognizable but not recognizable
  (`exists_not_tm2Recognizable_univ`, `tm2CoRecognizable_univ`).
- `CFGRegularity.lean`: universality many-one reduces to regularity of context-free languages,
  through a grammar for `L # {0,1}* ∪ T* # {0ⁿ1ⁿ}`, which is regular iff `L` is every word
  (`{0ⁿ1ⁿ}` is not regular, by Myhill–Nerode), so `REG_CFG` is undecidable
  (`exists_not_tm2Decidable_isRegular`).
- `PCPBinary.lean`: PCP over any finite alphabet many-one reduces to PCP over `Bool` through an
  injective unary code (`manyOneReducible_pcp_bool`), so PCP over `Bool` is undecidable
  (`not_tm2Decidable_pcp_bool`).
- `PCPUniversality.lean`: over a finite alphabet, the complement of PCP many-one reduces to
  universality of context-free grammars (`manyOneReducible_not_pcp_univ`): `univGrammar P`
  generates the complements of the two list languages (indices in unary), so it generates every
  word iff `P` has no solution (`forall_mem_language_univGrammar_iff`).
- `TuringReducible.lean`: Turing reducibility of sets through their characteristic functions on
  Mathlib's `≤ᵀ` (Sipser, §6.3): decidability transfers down `≤ᵀ`
  (`ComputablePred.of_turingReducible`), the halting set is not Turing reducible to a decidable
  set, many-one reductions are Turing reductions, and every set is Turing equivalent to its
  complement, which for the halting set is not many-one reducible to it.
- `REComplete.lean`: the halting set is recognizable and every recognizable predicate one-one
  reduces to it (`oneOneReducible_haltingSet`, through the codes `comp c (const n)`), so a
  predicate is recognizable iff it many-one (or one-one) reduces to the halting set
  (`rePred_iff_manyOneReducible_haltingSet`, `rePred_iff_oneOneReducible_haltingSet`).
- `URMBridge.lean`: URM-computable partial functions (upstream `Cslib.URM`) are partial
  recursive (`URM.partrec_of_computable`), so URM-decidable and URM-recognizable predicates are
  decidable and recognizable by `FinTM2` machines. The converse direction is the wanted theorem
  `partrec_to_urm` in `WantedExt/TheoryOfComputation/PartrecToURM.lean`.
- `ChurchTuring.lean`: the proved URM ⇒ TM direction of the Church-Turing equivalences, with
  the other equivalences registered in `WantedExt/TheoryOfComputation/`.
- `CounterMachines.lean`, `RAMMachines.lean`: counter (Minsky) machines and random-access
  machines with their decidable predicates; their equivalences with Turing machines are wanted
  theorems in `WantedExt/TheoryOfComputation/`.
- `Myhill.lean`: the easy direction of Myhill's isomorphism theorem: a computable bijection
  between two predicates gives a one-one equivalence.
- `RecursionTheorem.lean`: self-reference through Mathlib's recursion theorem
  (`Nat.Partrec.Code.fixed_point₂`): a code that outputs its own number (`exists_quine`) and one
  that halts exactly on its own number (`exists_dom_eq_singleton_encode`).
- `Hindman.lean`: Liao's computable eight-coloring of `ℕ` for which no infinite `IsPi 3` set has
  all its nonempty finite sums of distinct elements monochromatic
  (`exists_computable_coloring_no_pi_three_hindman_solution`).

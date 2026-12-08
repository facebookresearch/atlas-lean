# Week 6 — Soundness and completeness of the design LP

[Course overview](../automated-mechanism-design.md) · Previous: [Week 5](week-05-compile.md) · Next: [Week 7](week-07-deterministic.md)

**Prerequisites.** Weeks 4–5.

**Objectives.**

1. Prove that every feasible LP vector *implements* a DSIC, ex-post IR mechanism with the same value (soundness).
2. Prove that every DSIC, ex-post IR mechanism in the real class gives a feasible vector with the same rule and value (completeness).
3. Do the same for the Bayesian LP, keeping positive-mass and zero-mass fibers apart.

## Lesson

**Soundness.** Let `x ≥ 0` satisfy `Ax ≤ b` for the LP of week 5. Then:

- `decode(x)` is a mechanism. N⁺ and N⁻ give `∑_o z(r, o) ≤ 1` and `≥ 1`, hence `= 1` at **every** profile. `x ≥ 0` gives nonnegativity, and F gives zero mass on forbidden outcomes.
- By the coefficient lemma, the IR and IC rows say exactly `U_i(r_i; r) ≥ 0` and `U_i(r_i; r') ≤ U_i(r_i; r)`. So `decode(x)` is ex-post IR and DSIC.
- `c·x = S(decode x)`.

No premise beyond `x ≥ 0` and `Ax ≤ b` is used.

**Completeness.** Let `m` be any DSIC, ex-post IR mechanism with real probabilities and real charges, defined at every profile, including profiles with `π(r) = 0`. Then `encode(m) ≥ 0` satisfies every row, and `c·encode(m) = S(m)`. The proof reads the same equivalences in the other direction. Rationality, boundedness and positive prior mass are not assumed.

**Corollary (value equality).** The set `{c·x : x feasible}` equals the set `{S(m) : m DSIC and ex-post IR}`. So the two problems are feasible together, have the same supremum, and attain it together. An optimal LP vector decodes to an optimal mechanism.

**Stated with the library's own predicates.** The two directions can be phrased without any separate notion of LP feasibility on the mechanism side: a mechanism is *admissible* when it respects the allowed outcomes and satisfies the selected predicates among dominant-strategy incentive compatibility, ex-post participation, Bayesian incentive compatibility and interim participation, as already defined for direct mechanisms. With the objective computed from a normalized prior, every feasible LP vector gives an admissible mechanism with the same probabilities, charges and objective; every admissible mechanism gives a feasible vector with the same objective; and the two problems have exactly the same set of attainable objective values, even when that set is empty.

**Bayesian LP.** Replace the IC rows by the BIC rows `(i, s → a)` of week 5 and the IR rows by interim rows `−∑_{r ∈ F_i(s)} π(r) U_i(s; r) ≤ 0`. Keep N⁺, N⁻ and F at **every** profile. The same two proofs go through, with the semantic side now "BIC and interim IR". On a zero-mass fiber `F_i(s)`, every row `(i, s → ·)` and the interim row for `s` are `0 ≤ 0`. The normalization rows at profiles in `F_i(s)` still bind, and the rows `(i, s' → s)` for positive-mass `s'` still read the table there.

## Exercises

**6.1 (warm-up).** Show that rows N⁺ and N⁻ together are equivalent to `∑_o z(r, o) = 1`.

*Answer.* N⁻ says `−∑_o z(r, o) ≤ −1`, that is `∑_o z(r, o) ≥ 1`. Together with N⁺, the sum is exactly 1.

**6.2 (derivation).** Write out completeness for the running example with `m = (0, 0; 1, 3)`.

*Answer.* `encode(m) = (z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻) = (0, 1, 1, 0, 0, 0, 3, 0)`. Rows 1–4 give `1 ≤ 1`, `−1 ≤ −1`, `1 ≤ 1` and `−1 ≤ −1`. Row 5 gives `0 ≤ 0`. Row 6 gives `−3 + 3 = 0 ≤ 0`. Row 7 gives `0 − 0 − 3 + 3 = 0 ≤ 0`. Row 8 gives `1 − 3 − 0 + 0 = −2 ≤ 0`. The objective is `c·x = 1/2·3 = 3/2 = S(m)`.

**6.3 (falsification: normalization at a null report).** One buyer has types `L = 1`, `H = 3` and `M = 2`, with `π(M) = 0`, and the Bayesian LP is used. A student drops N⁺ and N⁻ at `M` because "`M` never happens". Show that the LP now accepts a vector whose decoded table is not a mechanism. Then show that with the rows restored, the row `M` can still make `H` deviate.

*Answer.* Without normalization at `M`, the vector may set `z(M, sell) = z(M, keep) = 0`. Then `M`'s row is not a lottery, and every `M`-row of the LP is `0 ≤ 0`, so nothing rejects it. Decoding fails: there is no lottery to recover. With the rows restored, take `M ↦ (δ_sell, 0)` and the other rows as in week 3, Exercise 3.5. The BIC row `H → M` reads `1/2·[(3 − 0) − (3 − 3)] = 3/2 > 0`, so the LP correctly rejects the vector. The zero-probability report still needs a mass-one row, and it may be profitable for a positive-mass type.

**6.4 (falsification: rationality).** Explain why a completeness proof that first rounds `m` to rational probabilities is wrong.

*Answer.* Rounding changes the rule and can break DSIC or IR, for example when a constraint holds with equality at an irrational point. Concretely, take the running buyer with `L ↦ (no sale, charge 0)` and `H ↦ (sale with probability √2/4, charge 3√2/4)`. Both entries are irrational. The table is DSIC and IR, and the high type's participation constraint is tight: `3·(√2/4) − 3√2/4 = 0`. Rounding each entry to the nearest hundredth (`√2/4 ≈ 0.3536`, `3√2/4 ≈ 1.0607`) gives `0.35` and `1.06`, and then the high type gets `3·0.35 − 1.06 = −0.01 < 0`, so participation fails. Incentive compatibility fails too: the high type now prefers the low row, which gives `0 > −0.01`. Completeness must encode `m` itself. The theorem is about a real-valued class with rational data.

## Independent problem

Show that if the semantic problem has no DSIC, ex-post IR mechanism, the LP is infeasible. Then construct an instance with no feasible mechanism.

*Answer key.* By soundness, any feasible `x` would decode to such a mechanism, which contradicts the assumption. Example: one buyer, one outcome `o` with `v(θ, o) = −1` for every type, and the extra requirement of no positive transfers (`t ≥ 0`, encoded as `t⁻ = 0`). IR needs `−1 − t ≥ 0`, that is `t ≤ −1`, which contradicts `t ≥ 0`. No mechanism exists, so the LP with the extra rows `t⁻ ≤ 0` is infeasible. Without the no-positive-transfers rows, `t = −1` (paying the buyer 1) is feasible. Equivalently, every feasible vector of the program without those rows pays some report a subsidy, so adding them leaves nothing feasible.

## Boundary

The theorems relate two feasible sets and their values. They do not claim the LP is feasible or bounded, and they do not prescribe a solver. The Bayesian version is about interim constraints only and says nothing ex post.

## Formal statements

- Lesson: [`attainable_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean#L175) (Lean theorem), [`exists_rule_of_point`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean#L141) (Lean theorem), [`exists_point_of_rule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean#L163) (Lean theorem), [`admissible_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean#L86) (Lean theorem), [`isLPFeasible_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L455) (Lean theorem), [`isFeasibleRule_decode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L514) (Lean theorem), [`isLPFeasible_encode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L522) (Lean theorem), [`objectiveCoeff_dotProduct`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L375) (Lean theorem), [`isOptimalRule_decode_of_lp_optimal`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L538) (Lean theorem), [`lp_optimal_encode_of_isOptimalRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L548) (Lean theorem).
- Exercise 6.1: [`rowCoeff_dotProduct_normUpper`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L388) (Lean theorem), [`rowCoeff_dotProduct_normLower`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L393) (Lean theorem).
- Exercise 6.2: [`accepts_priceThree`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L144) (Lean theorem, local to its test module; reuse needs `import all`), [`realPoint_priceThree_Q`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L201) (Lean theorem, local to its test module; reuse needs `import all`), [`realPoint_priceThree_T`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L207) (Lean theorem, local to its test module; reuse needs `import all`), [`ex6_2`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L329) (Lean theorem), [`priceThree_isOptimal`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L218) (Lean theorem, local to its test module; reuse needs `import all`). Note: ex6_2 states the coordinates in the lesson's column order, the eight row values and right-hand sides in printed order, feasibility and the objective 3/2.
- Exercise 6.3: [`ex6_3_empty_row`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L255) (Lean theorem), [`ex6_3_sell_row`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L275) (Lean theorem). Note: On the lesson L/H/M instance with the Bayesian and interim rows.
- Exercise 6.4: [`ex6_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L387) (Lean theorem), [`isLPFeasible_encode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L522) (Lean theorem).
- Independent problem: [`ex6_indep_no_rule`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L288) (Lean theorem), [`ex6_indep_lp`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L299) (Lean theorem), [`ex6_indep_subsidy`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L307) (Lean theorem). Note: Implication via soundness (isFeasibleRule_decode) on the lesson instance; the no-positive-transfer rows are expressed as the conclusion that every feasible vector pays a subsidy.

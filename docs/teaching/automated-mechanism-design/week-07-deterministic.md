# Week 7 — Deterministic design and the value of lotteries

[Course overview](../automated-mechanism-design.md) · Previous: [Week 6](week-06-lp-correctness.md) · Next: [Week 8](week-08-certificates.md)

**Prerequisites.** Weeks 4–6.

**Objectives.**

1. Characterize deterministic rules inside the LP as binary rows.
2. Show that payment-free deterministic search is a finite enumeration whose answer embeds in the relaxation.
3. Prove a strict gap between deterministic and randomized payment-free design.

## Lesson

**Binary rows are point masses.** If `z(r, ·) ∈ {0, 1}^O` and `∑_o z(r, o) = 1`, exactly one entry equals 1, so the row is `δ_{a(r)}`. The converse is week 4, (4). With payments, only the `z` columns become binary. The charges `t⁺` and `t⁻` remain continuous, so the problem is a mixed-integer program, not a finite enumeration.

**Payment-free deterministic search.** With `t = 0`, a deterministic rule is a map `a : R → O` with `a(r) ∈ A(r)`. There are at most `|O|^{|R|}` such maps. The decision problem "is there a DSIC, ex-post IR map with score at least `G`?" is answered by checking each map. Each feasible map embeds as a feasible LP vector with the same score (its point-mass rule with zero charges is feasible exactly when the map respects `A`, is DSIC and is IR, and keeps the map's score; the semantic bridge of week 6 then gives the LP vector, whose participation rows use outside utility 0, as in this search), so the **LP optimum is an upper bound on the payment-free deterministic optimum**. Conitzer and Sandholm prove, in their model (one agent, no transfers, an objective `g(θ, o)` on type–outcome pairs, no participation requirement; Theorem 1 holds even when `g` is a generalized social welfare function `u + v` [CS, Definitions 1–2]), that the deterministic problem is NP-complete in general [CS, Theorem 1] and the randomized one is polynomial by LP [CS, Theorem 2]. Neither theorem is a claim about this course's extended setting with participation constraints or several agents; the classroom enumeration above may of course impose IR when it is selected. This week only uses the embedding and an explicit gap.

## Exercises

**7.1 (warm-up).** Prove the binary-row characterization.

*Answer.* The entries are 0 or 1 and sum to 1, so exactly one entry is 1. That row is `δ_o` for that `o`.

**7.2 (derivation: the strict gap).** Two equally likely types `L, H`; outcomes `A, B, C`; utilities `u_L = (3, 2, 0)` and `u_H = (3, 1, 0)`; no payments; the designer scores 1 for `(L, B)` and for `(H, A)`, and 0 otherwise. Ignore IR (all utilities are nonnegative).
(a) Show that every DSIC deterministic map is constant, and that the best constant map scores `1/2`.
(b) Show that `L ↦ B`, `H ↦ (A + C)/2` is DSIC and scores `3/4`.

*Answer.* (a) Both types rank `A > B > C` strictly. DSIC requires `u_L(a(L)) ≥ u_L(a(H))` and `u_H(a(H)) ≥ u_H(a(L))`. With the same strict ranking, the first says `a(L)` is weakly better than `a(H)` and the second says the opposite. So `a(L) = a(H)`. Constant `A` scores `1/2·0 + 1/2·1 = 1/2`, constant `B` scores `1/2`, and constant `C` scores 0. The maximum is `1/2`.
(b) `L` gets `u_L(B) = 2` from truth and `(3 + 0)/2 = 3/2` from lying. `H` gets `(3 + 0)/2 = 3/2` from truth and `u_H(B) = 1` from lying. Both rows hold. The score is `1/2·1 + 1/2·(1/2·1) = 3/4 > 1/2`.

**7.3 (falsification).** A student argues: "the LP optimum is attained at a vertex, vertices of a polytope with 0/1 data are integral, so randomization never helps." Find the error.

*Answer.* Zero-one coefficients do not guarantee integral vertices: `x + y = y + z = z + x = 1` has the unique solution `x = y = z = 1/2`. In this table the incentive rows even contain coefficients of magnitude 2 and 3. The decisive evidence is Exercise 7.2: under the uniform prior its feasible payment-free lottery scores `3/4`, above the payment-free deterministic optimum `1/2`.

**7.4 (extension).** Allow charges in the instance of 7.2 but keep a deterministic outcome map and a score that ignores charges. What is the optimum?

*Answer.* The score is 1, from week 4, Exercise 4.3 (`t_H − t_L ∈ [1, 2]`). No real lottery rule can do better, with any charges and with or without DSIC or IR: the uniform-prior score is `1/2·q(L)(B) + 1/2·q(H)(A) ≤ 1` because each probability is at most 1. The charged deterministic rule is feasible and attains that bound. If the two rewarded entries are instead assigned raw weight `2`, the score is `2`, but the rows are not lotteries. Deterministic outcomes with continuous payments are a different feasible set from payment-free design.

## Independent problem

Find the optimal **randomized** payment-free mechanism for the instance of 7.2, and certify optimality.

*Answer key.* Write `H ↦ (a, b, c)` and `L ↦ (a', b', c')` as lotteries over `(A, B, C)`. The score is `(a + b')/2`. The IC rows are `IC_L: 3a + 2b ≤ 3a' + 2b'` and `IC_H: 3a' + b' ≤ 3a + b`.
*Attainer:* `L ↦ B` and `H ↦ (2/3)A + (1/3)C`. Check: `IC_L: 2 ≤ 2` and `IC_H: 1 ≤ 2`. The score is `(2/3 + 1)/2 = 5/6`.
*Bound:* `a + b' = (1/3)(3a + 2b − 3a' − 2b') + a' + (5/3)b' − (2/3)b`. By `IC_L` the first term is at most 0, and `−(2/3)b ≤ 0`. So `a + b' ≤ a' + (5/3)b' ≤ (5/3)(a' + b') ≤ 5/3`, and the score is at most `5/6`. So `5/6` is optimal. Part (b) of 7.2 was a strict improvement over deterministic rules, not the optimum. Optimality needed its own certificate.

## Boundary

The gap is one explicit instance. It does not say how large deterministic gaps can be in general. The NP-completeness results are cited from [CS], not proved here. With payments, deterministic outcomes still leave continuous charge variables.

## Formal statements

- Lesson: [`binary_iff_eq_single`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L97) (Lean theorem), [`isBinary_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L132) (Lean theorem), [`exists_binary_paymentFree_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L228) (Lean theorem), [`exists_binary_feasible_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L246) (Lean theorem), [`searchPaymentFree_eq_true_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L372) (Lean theorem), [`optPaymentFree_eq_coe_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L403) (Lean theorem), [`feasible_diracRule_zero_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L184) (Lean theorem), [`objective_diracRule_zero`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L202) (Lean theorem), [`participatesAt_some_zero_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L83) (Lean theorem), [`exists_point_of_rule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/LPBridge.lean#L163) (Lean theorem). Note: The search threshold is on the designer’s score (1 or 0 here), not revenue. The rational search accepts arbitrary weights; its real-probability correctness theorem requires a normalized prior agreeing with those weights at every profile. `priorR` embeds weights satisfying those premises; it does not renormalize them.
- Exercise 7.1: [`binary_iff_eq_single`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L97) (Lean theorem).
- Exercise 7.2: [`eq_of_isDSIC`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L101) (Lean theorem), [`objective_le_half`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L114) (Lean theorem), [`lottery_objective`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L173) (Lean theorem), [`strict_gap`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L183) (Lean theorem), [`const_feasible`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L124) (Lean theorem), [`optPaymentFree_table`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L142) (Lean theorem), [`ex7_2a_constants`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L203) (Lean theorem). Note: ex7_2a_constants proves that the three constants are feasible with scores 1/2, 1/2 and 0 and that 1/2 is the greatest feasible payment-free deterministic score; the table's outside utility is 0 and every utility is nonnegative, so its participation condition holds automatically, as the exercise assumes.
- Exercise 7.3: [`strict_gap`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L183) (Lean theorem). Note: Counterexample is formal; the total-unimodularity remark is prose.
- Exercise 7.4: [`ex4_3_ex7_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L170) (Lean theorem), [`ex7_4_score_le_one`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L467) (Lean theorem), [`ex7_4_real_attainer`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L523) (Lean theorem), [`ex4_3_dsic_iff`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L545) (Lean theorem), [`ex7_4_raw_weights`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L602) (Lean theorem). Note: Generic bound over any ordered field and a real attainer certified by the general compiler. ex7_4_raw_weights: with raw weight 2 on the rewarded entries the score is 2, the rows are nonnegative but sum to 2, so they are not lotteries, and the compiled program rejects the vector at the normalization row.
- Independent problem: [`optimalLottery`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean#L55) (Lean definition), [`optimalLottery_objective`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean#L90) (Lean theorem), [`objective_le_five_sixths`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean#L100) (Lean theorem), [`optimalLottery_isOptimal`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean#L134) (Lean theorem), [`lottery_lt_optimalLottery`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean#L152) (Lean theorem). Note: Over all payment-free real lotteries, with outside option 0 or none.

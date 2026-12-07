# Week 4 — Representation: when is a table a mechanism?

[Course overview](../automated-mechanism-design.md) · Previous: [Week 3](week-03-bayesian.md) · Next: [Week 5](week-05-compile.md)

**Prerequisites.** Weeks 1–3.

**Objectives.**

1. State and prove the correspondence between mechanisms and normalized coordinate tables with **split** transfers.
2. Say exactly which round trip is an identity and which is not.
3. Distinguish "payment-free" from "payments that the objective ignores".

## Lesson

Linear programs want nonnegative variables, while charges are signed. Write each charge as `t = t⁺ − t⁻` with `t⁺, t⁻ ≥ 0`. The **coordinates** of a table are `z(r, o) = q(r)(o)`, `t_i⁺(r)` and `t_i⁻(r)`.

- **Encode** a mechanism `m = (q, t)`: `z(r, o) = q(r)(o)`, `t⁺ = max(t, 0)`, `t⁻ = max(−t, 0)` (the canonical split).
- **Decode** coordinates with `z ≥ 0` and `∑_o z(r, o) = 1` for every `r`: `q(r)(o) = z(r, o)` and `t = t⁺ − t⁻`.

**Representation theorem.**

1. `decode(encode m) = m` for every mechanism, including mechanisms with irrational probabilities and charges at zero-prior profiles.
2. `encode(decode z)` equals `z` up to replacing each pair `(t⁺, t⁻)` by the canonical split of `t⁺ − t⁻`.
3. Decoding preserves the support (`z(r, o) = 0 ⟺ q(r)(o) = 0`), the sum one, every charge, every payoff `U_i(θ; r)` and the designer score.
4. A deterministic rule embeds by `z(r, o) = 1` if `o = a(r)` and 0 otherwise. This embedding preserves the same quantities.

*Proof.* (1) holds coordinatewise, using `max(t, 0) − max(−t, 0) = t`. (3) follows because each quantity is a function of `q(r)(o)` and `t⁺ − t⁻` only. (4) is week 1, Exercise 1.2: a point mass has support `{a(r)}` and sum one by definition, and its payoffs and score are the evaluations at `a(r)`.

## Exercises

**4.1 (warm-up).** Show that the splits `(t⁺, t⁻) = (3, 1)` and `(2, 0)` give the same charge, payoff and score. Which split is canonical?

*Answer.* Both give `t = 2`. Payoff and score depend on `t` only, so they agree. `(2, 0)` is canonical: it is the unique split with `t⁺·t⁻ = 0`. The noncanonical splits of `t = 2` are exactly `(2 + s, s)` for `s > 0`, and there are infinitely many. **Do not** state that a split is unique.

**4.2 (derivation).** Prove (2) in one line, and give a coordinate vector that is not of the form `encode m`.

*Answer.* `decode` forgets everything about `(t⁺, t⁻)` except their difference, and `encode` returns the canonical split of that difference. The vector with `t⁺ = 3, t⁻ = 1` at some profile is not in the image of `encode`.

**4.3 (falsification: payment-free versus ignored payments).** Use the instance of week 7: two equally likely types `L` and `H`, and outcomes `A, B, C` with `u_L = (3, 2, 0)` and `u_H = (3, 1, 0)`. The designer scores 1 for `(L, B)` and for `(H, A)`, ignores charges (`w = 0`), and requires DSIC. Show that if charges are allowed, the deterministic rule `L ↦ B, H ↦ A` can be made DSIC with score 1. Then explain why this is not a payment-free design.

*Answer.* The two incentive inequalities are `L`: `2 − t_L ≥ 3 − t_H` and `H`: `3 − t_H ≥ 1 − t_L`. Together they say `1 ≤ t_H − t_L ≤ 2`. Take `t_L = 0` and `t_H = 1`. The score is `1/2·1 + 1/2·1 = 1`. Payment-free means `t = 0` (the columns `t⁺, t⁻` are removed or fixed to 0). An objective that ignores charges still lets charges relax the incentive constraints. Week 7 shows that the payment-free deterministic optimum is `1/2`.

**4.4 (extension: real decision variables).** Let `q(sell) = 1/√2` and `q(keep) = 1 − 1/√2`. Is this a row? What does the theorem require of the LP?

*Answer.* It is a valid row, since both entries are nonnegative and the sum is 1. Completeness (week 6) must hold for such real mechanisms. The LP's data may be rational, but its feasible region must be read over the reals, and a completeness proof must not assume that every decision variable is rational.

## Independent problem

Show that if `t_i(r) ≥ 0` is required (no positive transfers), the canonical encoding has `t⁻ = 0`. Show also that requiring `t⁻ = 0` in the LP expresses exactly this restriction.

*Answer key.* If `t ≥ 0` then `max(−t, 0) = 0`. Conversely `t⁻ = 0` gives `t = t⁺ ≥ 0`, and every mechanism with `t ≥ 0` encodes with `t⁻ = 0`.

## Boundary

The representation is unique only modulo transfer splits. It carries risk-neutral expected quantities only. "No positive transfers", "a specified type pays 0" and "probabilities sum to 1" are three different constraints.

## Formal statements

- Lesson: [`ruleOfRows_coordinates`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L104) (Lean theorem), [`coordinates_ruleOfRows`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L97) (Lean theorem), [`encode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L245) (Lean definition), [`decodeT_encode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L257) (Lean theorem), [`encode_nonneg_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L263) (Lean theorem), [`objective_encode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L449) (Lean theorem), [`diracRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L69) (Lean definition), [`payoff_diracRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L73) (Lean theorem), [`objective_diracRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L192) (Lean theorem), [`isBinary_diracRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Search.lean#L142) (Lean theorem).
- Exercise 4.1: [`ex4_1`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L168) (Lean theorem), [`split_mul_eq_zero_iff`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L106) (Lean theorem), [`split_two_noncanonical`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L130) (Lean theorem).
- Exercise 4.2: [`encode_parts_mul_eq_zero`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L183) (Lean theorem), [`ex4_2`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L193) (Lean theorem), [`encode_decode_apply`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L142) (Lean theorem), [`encode_decode_eq_iff`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L154) (Lean theorem).
- Exercise 4.3: [`ex4_3_ex7_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L170) (Lean theorem), [`ex4_3_dsic_iff`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L545) (Lean theorem). Note: ex4_3_dsic_iff states the interval for every charge pair over any linearly ordered field, including ℝ, and that each inequality is one incentive row; it is about DSIC only (participation is in ex4_3_ex7_4).
- Exercise 4.4: [`ruleOfRows_coordinates`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L104) (Lean theorem), [`isLPFeasible_encode`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L522) (Lean theorem).
- Independent problem: [`ex4_indep`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L180) (Lean theorem), [`decodeT_nonneg_of_neg_part_eq_zero`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L172) (Lean theorem). Note: Both directions: in the canonical encoding t- = 0 iff t >= 0, and any nonnegative vector with t- = 0 decodes to a nonnegative charge.

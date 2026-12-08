# Week 8 — Exact rational certificates

[Course overview](../automated-mechanism-design.md) · Previous: [Week 7](week-07-deterministic.md) · Next: [Week 9](week-09-tractable.md)

**Prerequisites.** LP weak duality.

**Lean prerequisites** (all in [`RationalLPCertificate.lean`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L39)):

- [`checksLPGap`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L39) (computable Lean definition). It returns true exactly when `x ≥ 0`, `Ax ≤ b`, `y ≥ 0`, `Aᵀy ≥ c` and `0 ≤ b·y − c·x ≤ ε`, all over `ℚ`.
- [`checksLPGap_eq_true_iff`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L65) (Lean theorem). Acceptance is equivalent to that conjunction.
- [`real_feasible_and_gap_le_of_checks`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L81) (Lean theorem). Acceptance transfers to `ℝ`, and every **real** feasible competitor satisfies the one-sided bound.
- [`optimal_of_checks_zero`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L190) (Lean theorem). At `ε = 0` it gives primal and dual optimality over `ℝ`.

**Objectives.**

1. Run the checker by hand. Separate three verdicts: primal acceptance, a dual upper bound, and equality of objectives.
2. State the competitor quantifier correctly.
3. Recognize the rejections that matter: a negative dual weight, a reversed objective sign and a malformed primal.

## Lesson

The primal is: maximize `c·x` subject to `Ax ≤ b` and `x ≥ 0`. The dual is: minimize `b·y` subject to `Aᵀy ≥ c` and `y ≥ 0`. **Weak duality:** for any real primal-feasible `x'` and any dual-feasible `y`,

`c·x' ≤ (Aᵀy)·x' = y·(Ax') ≤ y·b`.

The first inequality uses `x' ≥ 0` and the second uses `y ≥ 0`. If `y` has a negative entry, the second step fails, and `b·y` is no longer an upper bound.

These are three different results:

- *Primal acceptance:* `x` is feasible. This is a lower bound on the optimum.
- *Dual bound:* `y` is dual feasible, so **every real** feasible `x'` has `c·x' ≤ b·y`. This is weak duality over `ℝ` and needs no accepted primal; the compiled-instance theorems listed below instead assume that the checker accepted the whole pair `(x, y)` at some `ε`.
- *Optimality:* both hold and `b·y − c·x ≤ ε`, so for every real feasible `x'`, `c·x' ≤ c·x + ε`. With `ε = 0`, `x` is optimal among all real feasible vectors, not only rational ones.

**Rational data, real competitors.** The instance data `A, b, c` and the candidates `x, y` are rational, so every check is a finite computation in `ℚ`. Casting `ℚ → ℝ` preserves sums, products and order, so an accepted certificate is also feasible over `ℝ`. Weak duality, applied over `ℝ` to the cast data, then bounds **every real** feasible `x'`. The competitor may have irrational coordinates; no rationality of competitors, and no existence of a rational optimum, is assumed. The only rational optimum used is the explicit candidate `x` itself. For the design LP (weeks 5–6), every real feasible vector decodes to an admissible mechanism with the same value, and every admissible real mechanism encodes to a feasible vector (charge splits need not be canonical), so the bound covers every admissible real mechanism.

The checker is not a solver. A rejected certificate says nothing about whether `x` is optimal.

## Exercises

**8.1 (warm-up).** Maximize `x₁ + x₂` subject to `x₁ + 2x₂ ≤ 4`, `3x₁ + x₂ ≤ 6` and `x ≥ 0`. Check `x = (8/5, 6/5)` and `y = (2/5, 1/5)` with `ε = 0`.

*Answer.* The checks run in order:

- `x ≥ 0`.
- Row 1: `8/5 + 12/5 = 4 ≤ 4`. Row 2: `24/5 + 6/5 = 6 ≤ 6`.
- `y ≥ 0`.
- Column 1: `2/5 + 3/5 = 1 ≥ 1`. Column 2: `4/5 + 1/5 = 1 ≥ 1`.
- `b·y = 8/5 + 6/5 = 14/5`, `c·x = 14/5`, and the gap is `0`.

The checker accepts, and `x` is optimal with value `14/5`.

**8.2 (derivation: a feasible but suboptimal primal).** Keep `y` and use `x = (1, 1)`.

*Answer.* The rows give `3 ≤ 4` and `4 ≤ 6`, so `x` is feasible. `c·x = 2` and the gap is `14/5 − 2 = 4/5`. The checker accepts with `ε = 4/5` and rejects with `ε = 0`. Feasibility is not optimality.

**8.3 (falsification: a negative dual weight).** Maximize `x` subject to `x ≤ 1` and `x ≤ 3`. Consider `y = (2, −1)`.

*Answer.* `Aᵀy = 2 − 1 = 1 ≥ 1`, so the column check passes. But `b·y = 2 − 3 = −1`, while `x = 1` is feasible with value 1. The "bound" is false. The checker rejects at the `y ≥ 0` test, and with any feasible primal the gap check also fails.

**8.4 (falsification: reversed objective, malformed primal).**
(a) A student enters `c = (−1, −1)` for the LP of 8.1 "to minimize". What does acceptance then certify?
(b) Is `x = (−1, 0)` accepted for the LP of 8.1?

*Answer.* (a) It certifies an optimum of `max −x₁ − x₂`, which is the point `x = (0, 0)`, not the problem intended. The checker certifies the LP it is given, and the compiler must produce `c` with the correct sign. (b) No. The rows hold (`−1 ≤ 4` and `−3 ≤ 6`), but the check `x ≥ 0` fails. Nonnegativity is a separate check.

## Independent problem

Certify the optimum of: maximize `2x₁ + x₂` subject to `x₁ + x₂ = 1`, `x₁ ≤ 3/4` and `x ≥ 0`. Write the equality as two rows.

*Answer key.* The rows are `x₁ + x₂ ≤ 1`, `−x₁ − x₂ ≤ −1` and `x₁ ≤ 3/4`. Primal `x = (3/4, 1/4)` has value `7/4`. Dual `y = (1, 0, 1)`: column 1 is `1 − 0 + 1 = 2 ≥ 2`, column 2 is `1 − 0 = 1 ≥ 1`, and `b·y = 1 − 0 + 3/4 = 7/4`. The gap is 0. The two weights on the equality combine into one free multiplier, `y₁ − y₂ = 1`.

## Boundary

The checker certifies a given rational LP and given rational candidates. It does not find candidates, it makes no claim about running time, and it does not show that the LP encodes the intended design problem. That last part is the job of weeks 5–6.

## Formal statements

- Lesson: [`checksLPGap`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L39) (Lean definition), [`checksLPGap_eq_true_iff`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L65) (Lean theorem), [`real_feasible_and_gap_le_of_checks`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L81) (Lean theorem), [`optimal_of_checks_zero`](../../../MathlibExt/Analysis/Convex/RationalLPCertificate.lean#L190) (Lean theorem), [`primal_of_checks`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L773) (Lean theorem), [`objective_le_dual_of_checks`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L793) (Lean theorem), [`optimalRule_of_checks_zero`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesisLP.lean#L820) (Lean theorem), [`weak_linear_programming_duality`](../../../MathlibExt/Analysis/Convex/LinearProgrammingWeakDuality.lean#L36) (Lean theorem).
- Exercise 8.1: [`ex8_1_accepted`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L38) (Lean theorem), [`ex8_1_optimal`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L89) (Lean theorem).
- Exercise 8.2: [`ex8_2_accepted_gap`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L44) (Lean theorem), [`ex8_2_rejected_zero`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L48) (Lean theorem).
- Exercise 8.3: [`ex8_3_negative_dual`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L60) (Lean theorem).
- Exercise 8.4: [`ex8_4a_reversed`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L74) (Lean theorem), [`ex8_4b_malformed`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L67) (Lean theorem), [`ex8_4a_rejects_intended`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L105) (Lean theorem).
- Independent problem: [`ex8_indep_accepted`](../../../MathlibExtTest/Analysis/Convex/CourseExercisesLP.lean#L81) (Lean theorem).

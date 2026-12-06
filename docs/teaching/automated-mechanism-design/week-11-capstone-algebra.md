# Week 11 — Capstone algebra: optimal two-type screening

[Course overview](../automated-mechanism-design.md) · Previous: [Week 10](week-10-vcg-benchmark.md) · Next: [Week 12](week-12-certificate-replay.md)

**Prerequisites.** Weeks 2 and 5.

**Lean prerequisites** (in [`Screening.lean`](../../../Domains/Economics/Screening.lean#L46); [blueprint notes](../../../blueprint/roadmap/GameTheory/mechanism-design/screening-with-two-types/README.md)):

- [`Screening.Menu`](../../../Domains/Economics/Screening.lean#L46) (Lean structure with fields `qL tL qH tH : ℝ`) and [`Screening.utility`](../../../Domains/Economics/Screening.lean#L57) `θ q t = θ q − t`.
- [`Screening.IndividuallyRational`](../../../Domains/Economics/Screening.lean#L61) and [`Screening.IncentiveCompatible`](../../../Domains/Economics/Screening.lean#L66) (Lean definitions, with outside utility 0).

Take `θL = 1`, `θH = 3`, `qθ = x_θ` (the sale probability) and `tθ` the charge. Then `IndividuallyRational 1 3 m` and `IncentiveCompatible 1 3 m` are exactly the IR rows and the two cross rows of week 2. The `Menu` fields are unrestricted reals, so the bound `x ∈ [0, 1]` is a separate hypothesis. The library's [`secondBestMenu_ir_ic`](../../../Domains/Economics/Screening.lean#L108) is about a different model, with quadratic cost and continuous quality. It is **not** the bound proved below.

**Objectives.**

1. Derive the revenue bound from the constraints alone, for arbitrary real charges and allocations in `[0, 1]`.
2. Exhibit a mechanism that attains the bound and check all four ordered pairs and both IR rows.
3. Separate a comparison of two prices from a global optimality bound.

## Lesson: the bound

From `IR_L: x_L − t_L ≥ 0` and `IC_{H→L}: 3x_L − t_L ≤ 3x_H − t_H`:

- `t_L ≤ x_L`, using `IR_L` once;
- `t_H ≤ 3x_H − 3x_L + t_L ≤ 3x_H − 2x_L`, using `IC_{H→L}` and then `IR_L` again.

Adding the two lines gives

**`t_L + t_H ≤ 3x_H − x_L`.**

This is `IR_L` with weight 2 and `IC_{H→L}` with weight 1. With the equal prior, revenue `= (t_L + t_H)/2 ≤ (3x_H − x_L)/2 ≤ 3/2`, using `x_H ≤ 1` and `x_L ≥ 0`. Neither `IR_H` nor `IC_{L→H}` was used.

**Attainer.** `m* = (x_L, t_L; x_H, t_H) = (0, 0; 1, 3)`, the posted price 3.

## Exercises

**11.1 (warm-up: check the attainer).**

*Answer.* IR: `U(L; L) = 0 − 0 = 0` and `U(H; H) = 3 − 3 = 0`. `IC_{H→L}`: `3·0 − 0 = 0 ≤ 0`. `IC_{L→H}`: `1 − 3 = −2 ≤ 0`. The diagonal pairs hold trivially. Revenue is `(0 + 3)/2 = 3/2`, which equals the bound, so `m*` is optimal.

**11.2 (falsification: where incentives bind).** Show that `(1, 1; 1, 3)` is IR and earns more than `3/2` "on paper", yet is not a mechanism we may use.

*Answer.* IR: `1 − 1 = 0` and `3 − 3 = 0`. The "revenue" `(1 + 3)/2 = 2 > 3/2`. But `H` truthfully gets `0` and by reporting `L` gets `3 − 1 = 2`. It violates `IC_{H→L}`, which is exactly the constraint the bound uses.

**11.3 (derivation: a different prior).** Let `P(H) = 1/4`. Compare price 1 and price 3.

*Answer.* Price 1 sells to both types: revenue `1`. Price 3 sells only to `H`: revenue `(1/4)·3 = 3/4`. Price 1 earns more. This is a comparison of two mechanisms, not yet a bound.

**11.4 (extension: the global bound for any prior).** Show that the optimal revenue at `P(H) = p ∈ [0, 1]` is `max{1, 3p}`.

*Answer.* Weight `t_L ≤ x_L` by `1 − p` and `t_H ≤ 3x_H − 2x_L` by `p`:
`R = (1 − p)t_L + p t_H ≤ (1 − 3p)x_L + 3p x_H ≤ (1 − 3p)x_L + 3p`.

- If `p ≤ 1/3`, the maximum over `x_L ∈ [0, 1]` is at `x_L = 1`, giving `1`.
- If `p ≥ 1/3`, it is at `x_L = 0`, giving `3p`.

Price 1 attains `1` and price 3 attains `3p`, so the bound is tight. The threshold rule chooses price 1 at `p = 1/3`, where both prices earn `1`. Exercise 11.3 is the case `p = 1/4`. The preceding weighting argument uses `0 ≤ p ≤ 1`. The algebraic extension to `p > 1` does not multiply low participation by the negative number `1 − p`: instead write revenue as `t_L + p(t_H − t_L)` and use low participation and high-to-low IC. Outside `[0,1]` this is a weighted charge, not expected revenue.

## Independent problem

Generalize to types `0 ≤ θL < θH` with the equal prior. Show that the optimal revenue is `max{θH/2, θL}`.

*Answer key.* `t_L ≤ θL x_L` and `t_H ≤ θH x_H − (θH − θL)x_L`. So `t_L + t_H ≤ θH x_H + (2θL − θH)x_L ≤ θH + max(0, 2θL − θH) = max(θH, 2θL)`. Revenue is at most `max(θH/2, θL)`. Price `θH` attains `θH/2` and price `θL` attains `θL`.

## Boundary

The result is for one buyer, one item, two types and the stated priors. It allows lotteries and arbitrary signed charges, so no restriction to posted prices is assumed: the bound covers every DSIC IR table. With one agent, BIC coincides with DSIC only when both types have positive mass (as under the equal prior). At `p = 0` or `p = 1` the interim comparison for the absent type is vacuous, so Exercise 11.4 is a statement about DSIC tables, not about BIC. It is not a multi-item result.

## Formal statements

- Lesson: [`charge_sum_le`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L75) (Lean theorem), [`three_mul_sub_le`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L81) (Lean theorem), [`revenue_le`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L88) (Lean theorem).
- Exercise 11.1: [`postedThree_utilities`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L105) (Lean theorem), [`postedThree_individuallyRational`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L118) (Lean theorem), [`postedThree_incentiveCompatible`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L123) (Lean theorem), [`postedThree_optimal`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L135) (Lean theorem).
- Exercise 11.2: [`fullExtraction_individuallyRational`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L157) (Lean theorem), [`fullExtraction_high_deviation`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L162) (Lean theorem), [`fullExtraction_not_incentiveCompatible`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L169) (Lean theorem), [`fullExtraction_revenue`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L176) (Lean theorem).
- Exercise 11.3: [`revenueAt_quarter`](../../../Domains/Economics/MechanismDesign/TwoValueBuyer.lean#L195) (Lean theorem).
- Exercise 11.4: [`revenueAt_le_max`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerPrior.lean#L54) (Lean theorem), [`thresholdMenu_optimal`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerPrior.lean#L75) (Lean theorem). Note: This is a bound over probability menus with IR and both IC rows (DSIC). It is not a statement about BIC at p in {0,1}, where an off-support interim comparison is vacuous.
- Independent problem: [`ex11_indep_le`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L70) (Lean theorem), [`ex11_indep_attained`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L90) (Lean theorem).

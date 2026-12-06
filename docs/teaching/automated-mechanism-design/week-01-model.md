# Week 1 — Model a finite instance and evaluate a fixed rule

[Course overview](../automated-mechanism-design.md) · Next: [Week 2](week-02-deviations.md)

**Prerequisites.** Finite probability (a distribution is a nonnegative vector summing to one) and quasilinear utility.

**Lean prerequisites.** In [`RevelationPrinciple.lean`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L80), a direct mechanism is a map from type profiles to an arbitrary outcome type `O`, and utilities have the shape `u : ∀ i, Θ i → O → ℝ`. This week makes `O` concrete: a lottery together with a vector of charges.

**Objectives.** By the end of the week a student can

1. write a finite instance completely: agents, types, joint prior, outcomes, allowed outcomes, valuations, outside option and a linear designer score;
2. check whether a proposed table is a mechanism at **every** profile;
3. evaluate a fixed rule's utility, revenue and welfare exactly.

## Lesson

An *instance* is the tuple `(N, (T_i), π, O, A, (v_i), g, w)` from the [conventions](../automated-mechanism-design.md#conventions-used-in-every-week). Conitzer and Sandholm [CS, Definition 1] state the single-agent case: a finite outcome set, a finite type set with a distribution, a utility `u(θ, o)` and an objective `g(θ, o)`. Footnote 3 of [CS] requires every table to be listed explicitly, and we keep that assumption until week 9.

A *rule* (direct mechanism) assigns each profile `r` a **row**:

- a lottery `q(r)` with `q(r)(o) ≥ 0`, `∑_o q(r)(o) = 1`, and `q(r)(o) = 0` whenever `o ∉ A(r)`;
- a charge `t_i(r) ∈ ℝ` for every agent.

A deterministic rule `a : R → O` with charges `t` is the special case `q(r) = δ_{a(r)}`, the point mass at `a(r)`.

**Point-mass evaluation.** If `q(r) = δ_{a(r)}`, then `∑_o δ_{a(r)}(o) v_i(θ_i, o) = v_i(θ_i, a(r))`, because the only nonzero term is `o = a(r)`. So `U_i(θ_i; r) = v_i(θ_i, a(r)) − t_i(r)`, which is the formula of AGT Definition 9.15. A deterministic mechanism loses nothing by being written as a lottery table.

**Designer score.** `S = ∑_r π(r) [∑_o q(r)(o) g(r, o) + ∑_i w_i(r) t_i(r)]`. It is linear in the table entries, which is what makes weeks 5–6 possible.

**Running example (used until week 12).** One buyer and one item. The types are `L` and `H` with `v(L, sell) = 1`, `v(H, sell) = 3` and `v(·, keep) = 0`. The prior is `π(L) = π(H) = 1/2`, the outcomes are `O = {sell, keep}`, and the seller values the item at zero.

## Exercises

**1.1 (warm-up: the checker).** Which rows are valid when `A(r) = O`? Answer the same question for `A(r) = {sell}`.
(a) `q = (sell 1, keep 1)`, (b) `q = (sell −1/2, keep 3/2)`, (c) `q = (sell 1/2, keep 1/2)`, (d) `q = (sell 0, keep 1)`.

*Answer.* (a) sums to 2, so the checker rejects it under either `A`. (b) sums to 1 but has a negative entry, so it is rejected: checking the sum alone is not enough. (c) is valid when `A(r) = O` and invalid when `A(r) = {sell}`, because it puts mass 1/2 on a forbidden outcome. (d) is valid when `A(r) = O` and invalid when `A(r) = {sell}`. The three conditions (nonnegativity, sum one, support in `A(r)`) are independent: with `A(r) = O`, (a) fails only the sum and (b) fails only nonnegativity; with `A(r) = {sell}`, (c) fails only the support condition.

**1.2 (warm-up: point mass).** Prove `U(θ; r) = v(θ, a(r)) − t(r)` for `q(r) = δ_{a(r)}`.

*Answer.* `∑_o δ_{a(r)}(o) v(θ, o) = 1·v(θ, a(r)) + ∑_{o ≠ a(r)} 0·v(θ, o) = v(θ, a(r))`. Subtract the charge.

**1.3 (derivation: evaluate a posted offer).** The posted price 2 is the rule `H ↦ (δ_sell, 2)`, `L ↦ (δ_keep, 0)`. Compute each type's utility, the expected revenue and the expected welfare. Then do the same for the giveaway at price 0, `L, H ↦ (δ_sell, 0)`.

*Answer.* Posted price 2: `U(H; H) = 3 − 2 = 1` and `U(L; L) = 0`. Revenue `= 1/2·0 + 1/2·2 = 1`. Welfare (buyer value plus seller value 0) `= 1/2·0 + 1/2·3 = 3/2`.
Giveaway: revenue `= 0` and welfare `= 1/2·1 + 1/2·3 = 2`. **Zero revenue does not mean zero welfare:** the giveaway has the highest possible welfare and no revenue. Revenue and welfare are different choices of `(g, w)`: revenue is `g = 0, w = 1` and welfare is `g(r, sell) = v(r, sell), w = 0`.

**1.4 (derivation: a lottery row).** Let `L ↦ (sell with probability 1/2, charge 1/2)` and `H ↦ (δ_sell, 2)`. Compute utilities, revenue and welfare.

*Answer.* `U(L; L) = 1/2·1 − 1/2 = 0` and `U(H; H) = 3 − 2 = 1`. Revenue `= 1/2·(1/2) + 1/2·2 = 5/4`. Welfare `= 1/2·(1/2·1) + 1/2·3 = 7/4`. The charge `1/2` is an *expected* charge. The table does not say whether the buyer pays 1 on a sale and 0 otherwise, or 1/2 every time. Week 2 returns to this.

**1.5 (falsification: check every profile).** Suppose a checker inspects only profiles with `π(r) > 0`. Take `π(H) = 1`, `π(L) = 0` and the table `H ↦ (δ_sell, 3)`, `L ↦ (sell 2, keep 0; charge 0)`. What does the checker accept? Why is that wrong?

*Answer.* It accepts, because the only positive-mass row (`H`) is valid. But a buyer of type `H` can still *report* `L`. That row is not a lottery, and "expected utility" `2·3 − 0 = 6` from it is meaningless. Validity is a property of the table at every report, not only at likely reports. Week 6 shows that zero-probability reports matter for incentives as well.

## Independent problem

Two buyers have independent values in `{1, 3}`, each equally likely. The outcomes are `{to 1, to 2, keep}`. The rule gives the item to the higher reported value, breaks ties in favor of buyer 1 and charges nothing. Write the four rows. Compute revenue and expected welfare.

*Answer key.* The rows are `(1,1) ↦ to 1`, `(1,3) ↦ to 2`, `(3,1) ↦ to 1` and `(3,3) ↦ to 1`, all with zero charges. Revenue is 0. Welfare is `(1 + 3 + 3 + 3)/4 = 5/2`.

## Boundary

The model fixes risk-neutral expected utility and signed **expected** charges. It does not describe risk preferences, it does not constrain realized payments in each lottery outcome, and it does not choose among the ways of realizing a lottery. The outside option is 0 unless stated. A table is valid only if every profile's row is valid, whatever the prior.

## Formal statements

- Lesson: [`Rule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L50) (Lean definition), [`payoff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L58) (Lean definition), [`objective`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L85) (Lean definition), [`Respects`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L53) (Lean definition), [`payoff_diracRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L73) (Lean theorem).
- Exercise 1.1: [`ex1_1`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L58) (Lean theorem), [`ex1_1_conditions`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L358) (Lean theorem), [`ex1_1_sell_only`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L372) (Lean theorem). Note: Lesson rows (a)-(d) at L, with A(L) = O and A(L) = {sell}. ex1_1_conditions gives the single failing condition named in the answer (sum, nonnegativity, support); ex1_1_sell_only shows that with only `sell` allowed rows (a) and (b) are also rejected, (a) failing sum and support and (b) failing nonnegativity and support.
- Exercise 1.2: [`payoff_diracRule`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L73) (Lean theorem).
- Exercise 1.3: [`ex1_3_posted_two`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L58) (Lean theorem), [`ex1_3_giveaway`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesSemantics.lean#L66) (Lean theorem). Note: The linked general-compiler objective takes prior-weighted coefficients as data (the instance supplies pi(r) g(r, o) and pi(r) w_i(r)); the semantic objective multiplies a normalized prior explicitly. The two agree when the coefficients are prior-weighted, as in these instances.
- Exercise 1.4: [`ex1_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L74) (Lean theorem), [`payoff_compress`](../../../MathlibExt/GameTheory/MechanismDesign/JointTransfers.lean#L48) (Lean theorem). Note: Numbers on the lesson instance; the realization point is the general compression theorem. The linked general-compiler objective takes prior-weighted coefficients as data (the instance supplies pi(r) g(r, o) and pi(r) w_i(r)); the semantic objective multiplies a normalized prior explicitly. The two agree when the coefficients are prior-weighted, as in these instances.
- Exercise 1.5: [`ex1_5`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L89) (Lean theorem).
- Independent problem: [`ex1_indep`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesExact.lean#L117) (Lean theorem). Note: The linked general-compiler objective takes prior-weighted coefficients as data (the instance supplies pi(r) g(r, o) and pi(r) w_i(r)); the semantic objective multiplies a normalized prior explicitly. The two agree when the coefficients are prior-weighted, as in these instances.

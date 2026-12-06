# Week 2 — Express all deviations

[Course overview](../automated-mechanism-design.md) · Previous: [Week 1](week-01-model.md) · Next: [Week 3](week-03-bayesian.md)

**Prerequisites.** Week 1 and dominant strategies.

**Lean prerequisites.**

- [`IsDominantStrategyIncentiveCompatible`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L80) (Lean definition): `u i (θ i) (f (update θ i θi')) ≤ u i (θ i) (f θ)` for all `i`, `θ` and `θi'`. See the [blueprint notes](../../../blueprint/roadmap/GameTheory/mechanism-design/revelation-principle/is-dominant-strategy-incentive-compatibl.md).
- [`revelationPrinciple_dominantStrategy`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L98) (Lean theorem; AGT Proposition 9.25).
- [`RandomizedMechanism.IsUniversallyTruthful`](../../../MathlibExt/GameTheory/MechanismDesign/RandomizedTruthfulness.lean#L48) and [`IsTruthfulInExpectation`](../../../MathlibExt/GameTheory/MechanismDesign/RandomizedTruthfulness.lean#L62) (Lean definitions; AGT Definition 9.38).

**Objectives.**

1. Write every unilateral deviation of a finite table as a linear inequality.
2. Apply the existing dominant-strategy predicate to tables by taking the outcome to be "lottery × charges".
3. Keep apart three properties: dominant-strategy incentive compatibility (DSIC) of the expected table, universal truthfulness, and participation.

## Lesson

**DSIC for tables.** A table is DSIC when, for every agent `i`, every profile `r` and every alternative report `a ∈ T_i`,

`∑_o q(r')(o) v_i(r_i, o) − t_i(r') ≤ ∑_o q(r)(o) v_i(r_i, o) − t_i(r)`, with `r' = (a, r_{−i})`.

The valuation is evaluated at the **true** type `r_i` on both sides. With one agent this is [CS, Definition 4] for randomized mechanisms with payments, after converting payments to the agent into charges.

**Bridge to the Lean predicate.** Take the outcome type to be `Contract = (lottery on O) × (charges)` and let `u i θ (q, t) = ∑_o q(o) v_i(θ, o) − t_i`. Then the displayed inequality is exactly `IsDominantStrategyIncentiveCompatible u f` for the rule `f(r) = (q(r), t(r))`. The predicate quantifies over all profiles and reports, and nothing else.

**What DSIC of a table does not say.** AGT Definition 9.38 separates *truthful in expectation* from *universally truthful*. Universally truthful means every deterministic mechanism in the support of a randomization is truthful. A lottery table records only expectations, so it cannot say which randomization over deterministic mechanisms produced it. Exercise 2.4 shows that one table can come from both a universally truthful randomization and one that is not universally truthful.

**Revelation principle.** If the strategies `s` form a dominant-strategy profile of an indirect mechanism `g`, then `θ ↦ g(s(θ))` is DSIC (Lean theorem above). Restricting the search to direct tables therefore loses nothing for dominant-strategy implementation.

## Exercises

**2.1 (warm-up: four ordered pairs).** For the running example (one buyer, types `L = 1`, `H = 3`) write the row as `(x_θ, t_θ)`, where `x_θ = q(θ)(sell)`. List all four DSIC inequalities. Show that DSIC is equivalent to the two cross inequalities.

*Answer.* The four inequalities are:

- `(L, L)`: `x_L − t_L ≤ x_L − t_L`.
- `(H, H)`: `3x_H − t_H ≤ 3x_H − t_H`.
- `(H → L)`: `3x_L − t_L ≤ 3x_H − t_H`.
- `(L → H)`: `x_H − t_H ≤ x_L − t_L`.

The diagonal pairs hold by reflexivity. So DSIC is equivalent to the conjunction of `(H → L)` and `(L → H)`. Conversely, those two inequalities together with the two trivial ones are all the inequalities that DSIC requires.

**2.2 (derivation: monotonicity and the payment sandwich).** For an incentive-compatible menu with buyer values 1 and 3, use the two cross inequalities to derive `x_H ≥ x_L` and `x_H − x_L ≤ t_H − t_L ≤ 3(x_H − x_L)`.

*Answer.* `(H → L)` gives `t_H − t_L ≤ 3(x_H − x_L)`. `(L → H)` gives `x_H − x_L ≤ t_H − t_L`. Chaining them gives `x_H − x_L ≤ 3(x_H − x_L)`, so `2(x_H − x_L) ≥ 0`, so `x_H ≥ x_L`. Participation alone is not enough: sell with probabilities `1/4` and `3/4` and charge zero at either report. Both types can participate, but the low type prefers the high report. The lower payment bound would read `1/2 ≤ 0`.

**2.3 (falsification: participation does not prevent deviations).** Show that `(x_L, t_L; x_H, t_H) = (1, 0; 1, 3)` is ex-post IR but not DSIC.

*Answer.* IR holds: `U(L; L) = 1 − 0 = 1 ≥ 0` and `U(H; H) = 3 − 3 = 0 ≥ 0`. But `H` reporting `L` gets `3·1 − 0 = 3 > 0`. IR compares each row with the outside option and never compares two rows.

**2.4 (extension: one table, two randomizations).** The table is `L ↦ (x = 1/2, t = 1/2)` and `H ↦ (x = 1, t = 2)`.
(a) Check DSIC.
(b) Randomization A: with probability 1/2 run "L buys at 1, H buys at 2", and otherwise "L gets nothing, H buys at 2". Show that it yields the table and is not universally truthful.
(c) Randomization B: post price 1 or price 3, each with probability 1/2, and let a buyer who is indifferent buy. Show that it yields the table and is universally truthful.

*Answer.* (a) `(H → L)`: `3·1/2 − 1/2 = 1 ≤ 3 − 2 = 1`, which holds with equality. `(L → H)`: `1 − 2 = −1 ≤ 1/2 − 1/2 = 0`, which holds.
(b) For `L`: `x = 1/2·1 + 1/2·0 = 1/2` and `t = 1/2·1 + 1/2·0 = 1/2`. For `H`: `(1, 2)`. In the first component `H` reporting `L` buys at 1 and gets `3 − 1 = 2 > 1`, so that component is not DSIC.
(c) At price 1 both types buy; `L` is indifferent and buys by the stated tie rule. At price 3 only `H` buys; `H` is indifferent and buys. For `L`: `x = 1/2`, `t = 1/2·1 = 1/2`. For `H`: `x = 1`, `t = 1/2·1 + 1/2·3 = 2`. Every posted price is DSIC, so B is universally truthful. The table is the same in (b) and (c). This course works with the table and makes **no** claim about which decomposition, if any, is universally truthful.

## Independent problem

The buyer has types `{1, 2, 3}`, equally likely. Check all six cross inequalities for `x = (0, 1/2, 1)`, `t = (0, 1/2, 3/2)`, and say which hold with equality.

*Answer key.* The truthful utilities are `0`, `2·1/2 − 1/2 = 1/2` and `3 − 3/2 = 3/2`.

- Type 1: reporting 2 gives `1/2 − 1/2 = 0` (equality); reporting 3 gives `1 − 3/2 = −1/2`.
- Type 2: reporting 1 gives `0`; reporting 3 gives `2 − 3/2 = 1/2` (equality).
- Type 3: reporting 1 gives `0`; reporting 2 gives `3/2 − 1/2 = 1`.

All six hold. Two hold with equality (`1 → 2` and `2 → 3`); the other four (`1 → 3`, `2 → 1`, `3 → 1`, `3 → 2`) hold strictly.

## Boundary

DSIC of a table compares *expected* utilities before the lottery is drawn. It is not truthfulness in every realization. Participation and incentive compatibility are separate families of inequalities, and neither implies the other.

## Formal statements

- Lesson: [`IsDominantStrategyIncentiveCompatible`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L80) (Lean definition), [`revelationPrinciple_dominantStrategy`](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L98) (Lean theorem), [`dsic_ruleOfRows_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis.lean#L115) (Lean theorem).
- Exercise 2.1: [`isFeasibleRule_menu_iff`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerCertificate.lean#L184) (Lean theorem), [`ex2_1_four_pairs`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L248) (Lean theorem), [`ex2_1_diagonal`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L278) (Lean theorem), [`ex2_1_dsic_iff`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L287) (Lean theorem). Note: The three 2.1 statements are about the compiled rule's dominant-strategy predicate alone, for every prior and every real menu, with no probability bounds or participation; the first linked theorem, which bundles DSIC with ex-post IR and valid probabilities, is a different statement.
- Exercise 2.2: [`ex2_2_monotone`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L40) (Lean theorem), [`ex2_2_sandwich`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L50) (Lean theorem), [`participationOnly`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L295) (Lean definition), [`ex2_2_participation`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L304) (Lean theorem).
- Exercise 2.3: [`ex2_3`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesCapstone.lean#L62) (Lean theorem). Note: Related examples in the library: the menu (1,1;1,3) and the first-price auction (IR, not DSIC).
- Exercise 2.4: [`ex2_4`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesRandomized.lean#L46) (Lean theorem), [`IsUniversallyTruthful`](../../../MathlibExt/GameTheory/MechanismDesign/RandomizedTruthfulness.lean#L48) (Lean definition). Note: Universal truthfulness checked as its definition (every component in the support DSIC) on the lesson components; the PMF-level predicate is not instantiated.
- Independent problem: [`three_type_table_ic`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesCompiler.lean#L139) (Lean theorem), [`three_type_table_ties`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesCompiler.lean#L145) (Lean theorem), [`three_type_table_strict`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L82) (Lean theorem), [`three_type_table_ties_not_strict`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesLowerHalf.lean#L95) (Lean theorem).

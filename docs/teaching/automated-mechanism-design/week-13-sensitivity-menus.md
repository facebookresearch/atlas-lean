# Week 13 — Sensitivity and menus

[Course overview](../automated-mechanism-design.md) · Previous: [Week 12](week-12-certificate-replay.md) · Next: [Week 14](week-14-frontier-seminar.md)

**Prerequisites.** Weeks 7 and 11.

**Lean prerequisites.** [`Taxation.HasTaxationMenus`](../../../MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L74) (Lean definition) and [`Taxation.taxationPrinciple_iff`](../../../MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean#L100) (Lean theorem; AGT Proposition 9.27, p. 226). They state that a deterministic quasilinear mechanism is DSIC iff, for each agent and each profile of the others' reports, the agent faces prices on outcomes and gets a utility-maximizing attainable outcome. See the [blueprint notes](../../../blueprint/roadmap/GameTheory/mechanism-design/the-taxation-principle/README.md).

**Objectives.**

1. Track how the optimum changes with the prior, and how it differs between the deterministic and lottery feasible sets.
2. Build the finite single-agent correspondence between DSIC tables and menus, with tie selection and the outside option specified.
3. Separate solving a fixed explicit table from approximating a whole family of distributions.

## Lesson

**Menus.** For a single-agent DSIC table `(q, t)` on types `T`, the *menu* is the image `M = {(q(θ), t(θ)) : θ ∈ T}`. It has at most `|T|` entries. Let `M⁺ = M ∪ {(no sale, 0)}`; this adds at most one entry.

- *Direct to menu:* by DSIC, the truthful entry `(q(θ), t(θ))` maximizes `θ`'s utility over `M`. If the table also satisfies IR against the outside entry, the truthful entry maximizes utility over `M⁺` as well.
- *Menu to direct:* given a finite menu that contains the outside entry, let each type choose a utility-maximizing entry, with a **specified tie selection**. The resulting rule is DSIC by construction and IR because the outside entry is worth 0.

If the tie selection picks the entry the original table assigned, the round trip returns the original rule and the same designer value. With a different tie selection, the round trip can change the value. Exercise 13.3 shows this.

**Two kinds of sensitivity.**

- *The prior moves the optimum.* In week 11 the optimal revenue is `max{1, 3p}`, and the optimal mechanism switches from price 1 to price 3 at `p = 1/3`, where the two tie.
- *The feasible set moves the optimum.* In week 11 a deterministic posted price is already optimal among lotteries: the bound is attained by a 0/1 allocation. In week 7, without payments, lotteries strictly beat deterministic rules: the best lottery earns `5/6` and the best deterministic rule `1/2` (both are proved; see the formal statements below). The two counterexamples answer different questions and should not be merged.

## Exercises

**13.1 (warm-up: the prior sweep).** Tabulate the optimal revenue over all DSIC, IR lottery menus and an optimal posted price for `p ∈ {0, 1/4, 1/3, 1/2, 1}`.

*Answer.*

| `p` | optimal revenue | optimal posted price |
|---|---|---|
| 0 | 1 | 1 |
| 1/4 | 1 | 1 |
| 1/3 | 1 | 1 or 3 |
| 1/2 | 3/2 | 3 |
| 1 | 3 | 3 |

At `p = 1/3` the optimum is not unique, even among menus. Week 11's bound is attained exactly when both inequalities in it are tight: low participation binds (`t_L = x_L`), the high-to-low incentive constraint binds (`t_H = t_L + 3(x_H − x_L)`), and, since the coefficient of `x_H` is positive, `x_H = 1`. That gives the menus `(x_L, x_L; 1, 3 − 2x_L)` for `0 ≤ x_L ≤ 1`, each with revenue `(2/3)x_L + (1/3)(3 − 2x_L) = 1`. They are IR and incentive compatible (the low-to-high constraint reads `1 − (3 − 2x_L) ≤ 0`). The posted prices `1` and `3` are the endpoints `x_L = 1` and `x_L = 0`.

**13.2 (derivation: the menu size bound).** Prove `|M| ≤ |T|` and that each truthful entry maximizes utility over `M`.

*Answer.* `M` is the image of a map defined on `T`. DSIC says `U(θ; θ) ≥ U(θ; θ')` for every `θ'`, and every element of `M` is some `(q(θ'), t(θ'))`.

**13.3 (falsification: duplicate rows and zero-utility ties).**
(a) Three types `{1, 2, 3}` have rows `(0, 0)`, `(1, 3)` and `(1, 3)`. What is `|M|`?
(b) The week 11 optimum `m* = (0, 0; 1, 3)` has menu `{(0, 0), (1, 3)}`. A student converts the menu back with the rule "on ties, pick the first listed entry", listing `(0, 0)` first. What revenue results?

*Answer.* (a) `|M| = 2`. Duplicate rows give one entry, so the bound `|T| = 3` is not tight. (b) Type `H` is indifferent: `3 − 3 = 0` versus `0`. The rule hands it `(0, 0)`, so revenue falls from `3/2` to `0`. With high-type mass `q`, these two choices earn `3q` and `0`; at `q = 0` their revenues agree. Recovering the original table requires its original tie choices. A designer-preferred choice instead maximizes the designer’s score among each type’s utility-maximizing entries of `M⁺`. With nonnegative type weights this cannot lower total designer value; it need not reproduce the original assignment.

**13.4 (derivation: an additive buyer with an exponential menu).** One buyer has `n` items and additive `0/1` values: type `t ∈ {0,1}^n` values bundle `s` at `∑_j t_j s_j`. The seller sells every item separately at price `1/2`, so type `t` takes the entry `(t, |t|/2)`. Show that this table is truthful and IR, and that its menu has exactly `2^n` entries.

*Answer.* The utility of type `t` from entry `(s, |s|/2)` is `∑_j (t_j s_j − s_j/2) = ∑_j s_j (t_j − 1/2)`. Each term is maximized at `s_j = t_j`, where it equals `t_j/2`. So the truthful entry maximizes utility over the whole menu, which is truthfulness. The empty bundle at price 0 is the entry of the type `0`, which gives IR. Different types receive different bundles, so the map `t ↦ (t, |t|/2)` is injective, and the menu has `|T| = 2^n` entries (`2^n − 1` in BGN's count, which omits the zero entry `(0; 0)`). The bound `|M| ≤ |T|` is attained, and it is exponential in the number of items. This is the separate-sale observation of [BGN, v2, p. 3].

**13.5 (extension: a point prior removes the week 7 gap).** In the instance of week 7, put all prior mass on `L`. Compare the deterministic and lottery optima.

*Answer.* The constant map `B` is DSIC and scores `1·1 = 1`, which is the largest score any rule can earn when only `(L, B)` counts. The deterministic optimum is therefore `1`, no lottery does better, and the gap is 0. The strict gap of week 7 depends on the prior as well as on the instance.

## Independent problem

An LP solves each fixed explicit instance exactly. Explain why this gives no menu-size bound that holds uniformly over all product distributions on `n` items.

*Answer key.* For a fixed table, the optimal menu has at most `|T|` entries, but `|T|` depends on the instance and is unbounded over the family. Continuous distributions are not finite tables at all. A uniform bound has the quantifier order "there exists `C` for all `F`". Solving each table gives "for all `F` there exists a mechanism", with the menu size depending on `F`.

## Boundary

The correspondence is for one agent, finite explicit types, risk-neutral utility and a stated tie selection. It is not a multi-item or continuous-type result.

## Formal statements

- Lesson: [`optimalLottery_isOptimal`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGapOptimum.lean#L134) (Lean theorem), [`objective_le_half`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L114) (Lean theorem), [`card_menu_le`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L135) (Lean theorem), [`card_menuWithOutside_le`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L139) (Lean theorem), [`isChoice_menu_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L155) (Lean theorem), [`exists_isChoice_value_ge`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L207) (Lean theorem), [`dsic_iff_isTruthful_toTable`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L245) (Lean theorem), [`objective_eq_designerValue_toTable`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L280) (Lean theorem), [`isChoice_menuWithOutside_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L166) (Lean theorem), [`IsChoice.isTruthful_isIR`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L182) (Lean theorem).
- Exercise 13.1: [`thresholdMenu_optimal`](../../../Domains/Economics/MechanismDesign/TwoValueBuyerPrior.lean#L75) (Lean theorem), [`prior_reverses_ranking`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L264) (Lean theorem), [`revenue_le_one`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesContinuum.lean#L36) (Lean theorem), [`continuumMenu_optimal`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesContinuum.lean#L47) (Lean theorem), [`optimal_iff`](../../../DomainsTest/Economics/MechanismDesign/CourseExercisesContinuum.lean#L77) (Lean theorem). Note: At p = 1/3 the optimal menus are exactly (x, x; 1, 3 - 2x), 0 <= x <= 1 (both directions).
- Exercise 13.2: [`card_menu_le`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L135) (Lean theorem), [`isChoice_menu_iff`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/Menus.lean#L155) (Lean theorem).
- Exercise 13.3: [`ex13_3a_duplicate_rows`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesis/CourseExercisesMenus.lean#L66) (Lean theorem), [`tie_choices`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L298) (Lean theorem).
- Exercise 13.4: [`separateSale_truthful`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesis/CourseExercisesMenus.lean#L40) (Lean theorem), [`separateSale_ir`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesis/CourseExercisesMenus.lean#L56) (Lean theorem), [`separateSale_card_menu`](../../../MathlibExtTest/GameTheory/MechanismDesign/FiniteSynthesis/CourseExercisesMenus.lean#L49) (Lean theorem). Note: The library example card_menu_indicator uses indicator utilities, a different model from this additive one.
- Exercise 13.5: [`no_gap_at_point_prior`](../../../MathlibExt/GameTheory/MechanismDesign/FiniteSynthesis/DeterministicGap.lean#L204) (Lean theorem).
- Independent problem: a discussion exercise; no formal statement is intended.

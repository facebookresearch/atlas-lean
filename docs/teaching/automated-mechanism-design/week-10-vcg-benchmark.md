# Week 10 — VCG as a benchmark, not an optimum

[Course overview](../automated-mechanism-design.md) · Previous: [Week 9](week-09-tractable.md) · Next: [Week 11](week-11-capstone-algebra.md)

**Prerequisites.** Weeks 1–2 and AGT Definitions 9.15–9.19 (pp. 218–219).

**Lean prerequisites** (in [`VCG.lean`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L91); [blueprint notes](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/README.md)):

- [`VCG.IsIncentiveCompatible`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L91), [`VCG.grovesPayment`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L97) and [`VCG.IndependentOfOwn`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L102) (Lean definitions).
- [`VCG.isIncentiveCompatible_groves`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L120) (Lean theorem; AGT Theorem 9.17). Its hypotheses are a finite agent set, an alternative rule that maximizes reported welfare at every profile, and pivot terms that do not depend on the agent's own report.
- [`VCG.isIncentiveCompatible_clarke`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L140) and [`VCG.clarke_utility_nonneg`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L156) (Lean theorems: the Clarke pivot, and IR for nonnegative valuations).

**Objectives.**

1. Specialize the Groves theorem to a finite instance with fixed tie-breaking.
2. Compare the second-price auction with a reserve-price auction on a concrete prior: payoffs, revenue and welfare.
3. Keep "beats VCG" apart from "is revenue-optimal".

## Lesson

The Lean predicate `VCG.IsIncentiveCompatible` quantifies over **all** valuation profiles `ι → A → ℝ`. A finite instance restricts reports to the declared types. Instantiating the universally quantified statement at those profiles gives DSIC on the finite instance. The finite comparison below is that instantiation together with explicit arithmetic.

**Instance.** Two buyers. Values are independent, each `1` or `3` with probability `1/2`, and there is one indivisible item. Ties go to buyer 1.

- **Second price (VCG with Clarke pivot).** The higher report wins, ties go to buyer 1, and the winner pays the other report.
- **Reserve 3.** The item is sold only to a report of 3, ties among 3s go to buyer 1, and the winner pays 3. With values in `{1, 3}`, the price `max(3, other report)` is always 3.

## Exercises

**10.1 (warm-up: the profile table).**

| profile `(v₁, v₂)` | prob. | second price: winner, price, utilities | reserve 3: winner, price, utilities |
|---|---|---|---|
| `(1, 1)` | 1/4 | 1, pays 1, `(0, 0)` | none, `(0, 0)` |
| `(1, 3)` | 1/4 | 2, pays 1, `(0, 2)` | 2, pays 3, `(0, 0)` |
| `(3, 1)` | 1/4 | 1, pays 1, `(2, 0)` | 1, pays 3, `(0, 0)` |
| `(3, 3)` | 1/4 | 1, pays 3, `(0, 0)` | 1, pays 3, `(0, 0)` |

**10.2 (derivation: DSIC and IR on the finite types).** Verify both properties for the reserve auction directly, and for the second-price auction from the Lean theorem.

*Answer.* Reserve 3: a buyer of value 1 gets 0 from truth. Reporting 3 either loses (0) or wins at price 3 (utility `−2`), so lying never helps. A buyer of value 3 gets 0 from truth whether winning or losing, and reporting 1 always loses (0). So the auction is DSIC, and every truthful utility is 0, so it is IR. Second price: the Groves theorem is about a rule defined on **all** valuation profiles, so first extend the finite rule. There are exactly two alternatives, "buyer 1 gets the item" and "buyer 2 gets the item". On every profile of real reported valuations, choose the one with the larger reported welfare, with ties going to the first. Because every alternative is one of these two, this choice maximizes reported welfare at every real profile. On the type profiles in `{1, 3}²` this extension is exactly "higher report, ties to buyer 1" (buyers 1 and 2 of the lesson are indices `0` and `1` in the formal statements). The Clarke pivot ignores the own report. `VCG.isIncentiveCompatible_clarke` gives IC, and `VCG.clarke_utility_nonneg` gives IR because values are nonnegative. Restricting the extension to the type profiles gives DSIC and IR of the finite second-price auction.

**10.3 (derivation: revenue and welfare).**

*Answer.* Second-price revenue is `(1 + 1 + 1 + 3)/4 = 3/2`, and reserve-3 revenue is `(0 + 3 + 3 + 3)/4 = 9/4`. Second-price welfare is `(1 + 3 + 3 + 3)/4 = 5/2`, and reserve-3 welfare is `(0 + 3 + 3 + 3)/4 = 9/4`. Profile by profile, the reserve changes revenue by `−1` at `(1, 1)`, by `+2` at `(1, 3)` and at `(3, 1)`, and by `0` at `(3, 3)`, so expected revenue rises by `(−1 + 2 + 2 + 0)/4 = 3/4`. Welfare changes only at `(1, 1)`, by `−1`, so the expected welfare loss `1/4` is all there. At `(1, 1)` the ordinary sale is better for revenue **and** for welfare: it earns `1` where withholding earns `0`. The reserve gains through the mixed profiles. The trade-off is between expected revenue and the welfare lost at `(1, 1)`, not opposite rankings at one profile.

**10.4 (falsification: beating a benchmark is not optimality).**
(a) A student concludes from 10.3 that reserve 3 is revenue-optimal. What is missing?
(b) With `P(v = 3) = 1/10` instead, compute both revenues.

*Answer.* (a) An upper bound over **all** DSIC, IR mechanisms, including lotteries. Beating one mechanism bounds nothing. (b) Reserve 3: `P(at least one 3)·3 = (1 − 81/100)·3 = 57/100`. Second price: `(81/100)·1 + (18/100)·1 + (1/100)·3 = 102/100`. Now the second-price auction earns more. Which mechanism is better depends on the prior.

## Independent problem

Prove that `9/4` is the maximum expected revenue over all DSIC, ex-post IR lottery mechanisms for the uniform `{1, 3}` instance.

*Answer key.* Fix buyer `i` and the other buyer's report. DSIC and IR at those two profiles give buyer `i`'s single-agent constraints IR_L and IC `H → L`. By week 11, `t_i(L, ·) + t_i(H, ·) ≤ 3x_i(H, ·) − x_i(L, ·) ≤ 3x_i(H, ·)`, using `x ≥ 0`. Sum over `i` and over the other buyer's report, then multiply by `1/4`:
`Revenue ≤ (3/4)·[x₁(H, L) + x₁(H, H) + x₂(H, H) + x₂(L, H)] ≤ (3/4)·3 = 9/4`.
The last step uses `x₁(r) + x₂(r) ≤ 1` at `(H, H)` and `x_i ≤ 1` elsewhere. Reserve 3 attains `9/4`. The optimality comes from this certificate, not from the comparison with VCG.

## Boundary

The VCG theorem is about incentives. It says nothing about revenue optimality, and VCG is not budget balanced in general (see the [blueprint note](../../../blueprint/roadmap/GameTheory/mechanism-design/vickrey-clarke-groves-mechanisms/vcg-is-not-budget-balanced.md)). The comparison holds for one prior. Continuous-value results such as AGT Ch. 13, Definitions 13.7–13.8 (p. 335) are background and are not used in these proofs.

## Formal statements

- Lesson: [`isIncentiveCompatible_groves`](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L120) (Lean theorem), [`isDominantStrategyIncentiveCompatible_ofTypes`](../../../MathlibExt/GameTheory/MechanismDesign/VCGTypeDomain.lean#L100) (Lean theorem), [`isDominantStrategyIncentiveCompatible_groves`](../../../MathlibExt/GameTheory/MechanismDesign/VCGTypeDomain.lean#L111) (Lean theorem), [`IsExPostIndividuallyRational`](../../../MathlibExt/GameTheory/MechanismDesign/VCGTypeDomain.lean#L61) (Lean definition).
- Exercise 10.1: [`TwoBidderReserve test, line 34`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L34) (kernel-checked test), [`TwoBidderReserve test, line 40`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L40) (kernel-checked test), [`TwoBidderReserve test, line 46`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L46) (kernel-checked test), [`TwoBidderReserve test, line 52`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L52) (kernel-checked test).
- Exercise 10.2: [`welfareChoice`](../../../MathlibExt/GameTheory/MechanismDesign/ClarkePivotTwoOutcomes.lean#L65) (Lean definition), [`welfare_le_welfareChoice`](../../../MathlibExt/GameTheory/MechanismDesign/ClarkePivotTwoOutcomes.lean#L83) (Lean theorem), [`secondPrice_isDominantStrategyIncentiveCompatible`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L221) (Lean theorem), [`secondPrice_isExPostIndividuallyRational`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L230) (Lean theorem), [`reserve_isDominantStrategyIncentiveCompatible`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L265) (Lean theorem), [`reserve_isExPostIndividuallyRational`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L277) (Lean theorem). Note: The welfare-maximizing extension is the two-alternative choice; no claim is made for more alternatives.
- Exercise 10.3: [`TwoBidderReserve test, line 120`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L120) (kernel-checked test), [`TwoBidderReserve test, line 127`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L127) (kernel-checked test), [`expectedRevenue_secondPrice`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L332) (Lean theorem), [`expectedRevenue_reserve_three`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L339) (Lean theorem), [`expectedWelfare_secondPrice`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L346) (Lean theorem), [`expectedWelfare_reserve_three`](../../../Domains/Economics/MechanismDesign/TwoBidderReserve.lean#L353) (Lean theorem).
- Exercise 10.4: [`TwoBidderReserve test, line 198`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L198) (kernel-checked test), [`rareHigh_reverses_revenue`](../../../DomainsTest/Economics/MechanismDesign/TwoBidderReserve.lean#L240) (Lean theorem, local to its test module; reuse needs `import all`). Note: rareHigh_reverses_revenue is a checked theorem inside the test file (not an exported library theorem).
- Independent problem: [`reserve_certificate_accepted`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesCompiler.lean#L80) (Lean theorem), [`reserve_isOptimal`](../../../MathlibExtTest/GameTheory/MechanismDesign/CourseExercisesCompiler.lean#L101) (Lean theorem). Note: General-compiler dual certificate (1/2 on low IR rows, 1/4 on high-to-low rows, 3/4 on normalization except all-low) encodes the per-bidder week-11 argument; optimality over all real rules by optimalRule_of_checks_zero.

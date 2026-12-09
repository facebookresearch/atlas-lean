# Week 11. Maximize on a range chosen in advance

**Status:** library theorems; exercises checked in [`lean/Ranges.lean`](lean/Ranges.lean) and [`lean/Capstone.lean`](lean/Capstone.lean), Part II.

**Objectives.** State maximal-in-range (MIR) with a range fixed before any report and an exact maximizer inside it; prove Groves truthfulness from the deviation step alone. Extend to maximal-in-distributional-range (MIDR): maximize expected reported welfare over a fixed set of normalized finite lotteries and use an own-report-independent pivot to make truth-telling optimal in expectation for a risk-neutral bidder. Separate truthfulness in expectation from universal truthfulness.

**Prerequisites.** Weeks 2 and 4. Declarations: `MathlibExt.GameTheory.MechanismDesign.VCG.grovesPayment`, `MathlibExt.GameTheory.MechanismDesign.VCG.grovesPayment_truthful`, `MathlibExt.GameTheory.MechanismDesign.VCG.othersWelfare_update`, `MathlibExt.GameTheory.MechanismDesign.VCG.IsIncentiveCompatible`, `MathlibExt.GameTheory.MechanismDesign.AffineMaximizer.MaximizesScore`, `MathlibExt.GameTheory.MechanismDesign.RandomizedMechanism.IsTruthfulInExpectation`, `MathlibExt.GameTheory.MechanismDesign.RandomizedMechanism.IsUniversallyTruthful`, `PMF`.

**Reading.** AGT §9.3.3 (Thm. 9.17), §9.5.3 (Def. 9.30, Prop. 9.31), §9.5.6 (Def. 9.38), §12.3.1; Dughmi §2.2 for the MIDR model and truthfulness in expectation. The common-seed construction below is derived here: draw an independent outcome for every menu entry before reports arrive, then return the draw for the chosen entry.

## Lesson

For a fixed range, the outcome chosen after a lie is a candidate the rule could have chosen at the truthful profile. Exact welfare maximization at that profile, not membership alone, gives the truthful choice at least as much welfare. Holding the other bidders' reports fixed, evaluate welfare using this bidder's true value and the others' reported values. With Groves payments the bidder's utility is that welfare minus a pivot unchanged by their own report. Let the menu move with the report and the proof breaks: a lie can move the bidder to a better menu even when each menu is maximized exactly.

For lotteries, replace each welfare by its expectation under a normalized `PMF`. At each report, the sampler must produce the law the MIDR rule selected. A supported rule may charge the realized Groves payment of the sampled outcome or the fixed expected Groves payment at that report. They have the same mean, and with an own-report-independent pivot both give truthfulness in expectation for risk-neutral bidders. Independence matters even with one possible outcome: charging the only bidder their own report gives a bidder of value `1` utility `0` for truth and `1` for reporting zero. Truthfulness in expectation also need not hold seed by seed: a coupling can keep every marginal fair and still reward a lie on one realization.

**Library results.**

- `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange.welfare_le`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange.grovesPayment_truthful`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange.isIncentiveCompatible`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.isMaximalInRange_iff_maximizesScore`.
- `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.rangeClarkePivot`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.rangeClarkePayment_nonneg`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInRange.rangeClarke_utility_nonneg`.
- `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInMenu`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.IsMaximalInMenu.isMaximalInRange`, `MathlibExt.GameTheory.MechanismDesign.MaximalInRange.singletonMenuRule_not_isIncentiveCompatible`.
- `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.IsMaximalInDistributionalRange`, `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.expectedUtility_truthful`, `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.isTruthfulInExpectation_of_payments`, `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.isMaximalInDistributionalRange_pure`.
- `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.CommonSeed.seedLaw_map_eval`, `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.CommonSeed.argmaxMechanism_isTruthfulInExpectation`.
- `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.fairCoin_isTruthfulInExpectation`, `MathlibExt.GameTheory.MechanismDesign.MaximalInDistributionalRange.fairCoin_not_isUniversallyTruthful`.

## Exercises

**11.1 (compute).** One agent, three alternatives worth `0`, `1`, `5`, zero transfers. The menu is `{1, 2}` if the report values alternative `0` at least as much as alternative `2`, and `{0, 1}` otherwise; the rule maximizes reported welfare in the current menu. Compute the outcome and utility of the truth and of the report `(5, 1, 5)`. Then compute the expected value of a fair coin and of a point mass for values `1` and `5`.

*Solution.* Truth: menu `{0, 1}`, outcome `1`, utility `1`. Lie: menu `{1, 2}`, outcome `2`, utility `5`; the lie gains `4` at Groves price `0`. Fair coin `3`, point mass `5`. Checked: `MovingMenu.rule_truth`, `MovingMenu.rule_lie`, `MovingMenu.menu_truth`, `MovingMenu.menu_lie`, `MovingMenu.profitable_lie` in `Capstone.lean`; `ex11_1_expectations`, `ex11_1_normalized`.

**11.2 (prove).** Prove the moving-menu rule maximizes in every menu; freeze the menu to `{1, 2}` and prove the same lie unprofitable. Prove that the argmax sampler of a two-law menu with zero pivots is truthful in expectation.

*Solution.* Case analysis gives `IsMaximalInMenu`. With the constant menu, `IsMaximalInMenu.isMaximalInRange` and `IsMaximalInRange.grovesPayment_truthful` apply. The sampler is `argmaxMechanism_isTruthfulInExpectation` with zero pivots. Checked: `MovingMenu.rule_isMaximalInMenu`, `MovingMenu.fixedRule_isMaximalInMenu`, `MovingMenu.fixed_lie_unprofitable`; `ex11_2_sampler`, `ex11_2_deviation`.

**11.3 (refute).** Show the moving-menu rule is not incentive compatible and is maximal in no fixed range. Show that the fair report-switched coin is truthful in expectation but not universally truthful.

*Solution.* The profitable lie refutes IC; a fixed range containing both chosen outcomes `1` and `2` would require the truthful choice to value `2` at least as much. The coin gives every report expected utility `(θ false + θ true)/2`, but for the seed `true` the truth gets `0` and the lie `1`. Checked: `MovingMenu.not_isIncentiveCompatible`, `MovingMenu.not_isMaximalInRange`; `ex11_3_coupling`, `ex11_3_same_expectation`. The library's own counterexample uses singleton menus on two alternatives worth `0` and `1`; the one here differs in alternatives, menus and values.

Next: [week 12](12-pricing.md).

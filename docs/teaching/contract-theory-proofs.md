# Contract Theory: proof and prerequisite index

[Course and solved problems](contract-theory.md) · [Research seminar](contract-theory-frontier.md) · [One-import capstone](examples/ContractTheoryCapstone.lean)

Start with the prerequisites in the second column. Module links are repository-relative. Expand `EU`, `Risk`, `HA`, `Screen`, `Binary`, `Add`, and `Team` using the exact namespaces below. These are abbreviations in this guide, not Lean aliases. For the numeric exercises follow the linked source file; in particular the binary and LP examples do not depend on a solver outside Lean.

| Week | Uses | Reusable declaration or specialization | Checked solution or boundary |
|---|---|---|---|
| 1. Lotteries | Finite probability | [EU](../../Domains/Economics/ExpectedUtility/VonNeumannMorgenstern.lean): `expectedUtility`, `expectedUtility_single`, `expectedUtility_mix` | [Mixing and off-path payments](../../DomainsTest/Economics/ContractPreferences.lean): `mix_value`, `off_path_prize` |
| 2. Risk | 1, finite Jensen | [Risk](../../Domains/Economics/Risk/FairInsurance.lean): `insuredWealth_self`, `expectedUtility_insuredWealth_le_full`; [certainty equivalents](../../Domains/Economics/Risk/CertaintyEquivalent.lean): `existsUnique_isCertaintyEquivalent` | [Certainty equivalent one, expected value two](../../DomainsTest/Economics/ContractPreferences.lean): `sqrt_preferences`, `certainty_equivalent`, `full_cover`; [incentive reversal](../../DomainsTest/Economics/HiddenAction.lean): `risk_averse_reversal` |
| 3. Observability | 1–2 | [HA](../../Domains/Economics/HiddenAction.lean): `payment`, `agentUtility`, `profit`, `LimitedLiability`, `Participates`, `profit_add_agentUtility`, `profit_le_observable`, `observable_attains` | [Participation at positive reservation utility; negative wages](../../DomainsTest/Economics/HiddenAction.lean): `high_reservation_refusal`, `negative_wage_refusal`, `observable_high` |
| 4. Choice | 3 | [HA](../../Domains/Economics/HiddenAction.lean): `BestResponse`, `StrictlyImplements`, `Selected`, `bestResponse_iff`, `exists_selected`, `selected_of_strict`, `revealed_payment_difference` | [Equal-law actions and revealed preference](examples/ContractTheoryCapstone.lean); [weak does not imply selected](../../DomainsTest/Economics/HiddenAction.lean): `favorable_boundary` |
| 5. Implementability | 3–4, [finite matrix alternative](../../MathlibExt/Analysis/Convex/LinearProgrammingDuality.lean) | [HA](../../Domains/Economics/ImplementableAction.lean): `WeaklyImplementable`, `HasCheaperRivalMixture`, `weaklyImplementable_iff_no_cheaperRivalMixture` | [Rival-only mixture exercises](../../DomainsTest/Economics/ImplementableAction.lean): `equalCost_wage`, `genuinelyMixed_obstruction`, `soleAction_weaklyImplementable` |
| 6. Min-pay LP | 4–5, [weak and strong LP duality for arbitrary finite index types](../../MathlibExt/Analysis/Convex/LinearProgrammingFiniteIndices.lean) | [HA](../../Domains/Economics/MinimumAgencyPayment.lean): `minPay_feasible_iff`, `minPayIR_feasible_iff`, `minPayObjective_dotProduct`, `exists_minPay`, `exists_optimal_contract_of_zero_cost`, `exists_optimal_contract` | [Revealing technology, reservation row and identical laws](../../DomainsTest/Economics/MinimumAgencyPayment.lean) |
| 7. Contract classes | 3–6, compact interval and finite actions | [Binary](../../Domains/Economics/BinaryContracts.lean): `exists_linear_dominating`, `exists_optimal_bounded_share`, `exists_optimal_linear_contract`, `signal_profit_gap`, `signal_profit_le` | [Zero reward, failure-heavy wages, oversharing, equal expected rewards, strict three-outcome gap](../../DomainsTest/Economics/BinaryContracts.lean) |
| 8. Binary capstone | 3–7 | [Worked project](../../DomainsTest/Economics/HiddenAction.lean): `high_weak_iff_spread`, `high_weak_iff`, `high_strict_iff`, `optimal_hidden` | [Exact capstone client](examples/ContractTheoryCapstone.lean): both actions at equality, selection vs strict implementation, observable contract; [independent inspection technology](../../DomainsTest/Economics/HiddenAction.lean): `inspection_threshold` |
| 9. Hidden types | 1, 3–4 | [Screen](../../Domains/Economics/Screening.lean): `Menu`, `utility`, `IndividuallyRational`, `IncentiveCompatible`; [single crossing](../../Domains/Economics/ScreeningOptimality.lean): `utility_strictIncreasingDifferences`, `incentiveCompatible_iff_paymentDifference`, `qL_le_qH_of_incentiveCompatible` | [Trading up, pooling, reversed qualities](../../DomainsTest/Economics/ScreeningOptimality.lean): `exercise09_1_tradeUpGains` through `exercise09_3_reversedQualities` |
| 10. Rents | 9 | [Screen](../../Domains/Economics/Screening.lean): `secondBestMenu_binding`, `secondBestMenu_ir_ic`; [rent bounds](../../Domains/Economics/ScreeningOptimality.lean): `informationRent_le_utility_high`, `secondBestMenu_utility_high` | [Positive/zero rent and removing a constraint](../../DomainsTest/Economics/ScreeningOptimality.lean): `exercise10_1_positiveRent` through `exercise10_4_zeroRent` |
| 11. Seller optimum | 9–10, square completion | [Screen](../../Domains/Economics/ScreeningOptimality.lean): `FeasibleMenu`, `sellerProfit`, `sellerProfit_le_bindingTransfers`, `secondBestMenu_optimal`, `secondBestMenu_qH_efficient`, `secondBestMenu_qL_lt_type` | [Feasible but suboptimal menu, equality, outside the regime](../../DomainsTest/Economics/ScreeningOptimality.lean): `exercise11_1_menuEntries` through `exercise11_5_outsideRegion` |
| 12. Bundles | 4, 7, additive finite sums | [Add](../../Domains/Economics/AdditiveContracts.lean): `thresholdReply_selected`, `thresholdReply_erase_bestResponse` | [Tie and complementarity examples](../../DomainsTest/Economics/AdditiveContracts.lean): `exercise_twoItems_tie`, `exercise_complementarity_refutes_threshold` |
| 13. Computation | 7, 12, rational arithmetic | [Add](../../Domains/Economics/AdditiveContracts.lean): `optimalShare_maximizes`, `optimalShare_earliest_maximizer`, `candidates_length_le`, `profitItemEvaluations_le`, `ratCast_optimalShare_hiddenAction`; [unrestricted wages](../../Domains/Economics/OptimalAdditiveContract.lean): `optimalShare_unrestricted` | [Finely represented input](../../DomainsTest/Economics/AdditiveContracts.lean): `exercise_twoItems_search`, `exercise_equal_profit_first_candidate`, `exercise_no_items`; [upper bound against every real wage](../../DomainsTest/Economics/OptimalAdditiveContract.lean): `two_items_unrestricted` |
| 14. Teams | 4, 7, 12–13, [strategic games](../../MathlibExt/GameTheory/StrategicGame.lean) | [Team](../../Domains/Economics/TeamContracts.lean): `game`, `isNash_successOnly_iff`, `isLeast_wage`, `exists_limitedLiability_isNash_iff`, `profit_marginalBonus_additive`, `PrincipalFavored` | [Actual effort profiles](../../DomainsTest/Economics/TeamContracts.lean): `additive_full_team_profit_solution`, `and_allShirk_nash_solution`, `and_lowBonus_allShirk_favored_solution`, `and_lowBonus_allWork_not_favored_solution` |

**Namespace key.** `EU` = `MathlibExt.Economics.ExpectedUtility`; `Risk` = `MathlibExt.Economics.Risk`; `HA` = `Domains.Economics.HiddenAction.Model`; `Screen` = `MathlibExt.Economics.Screening`; `Binary` = `Domains.Economics.BinaryContracts`; `Add` = `Domains.Economics.AdditiveContracts.Model`; `Team` = `Domains.Economics.TeamContracts.Model`. The screening exercises use `MathlibExt.Economics.Screening.Exercises`; other exercise files declare their own test namespaces. A link into a test file identifies a checked solution. Some solutions are module-private or anonymous; import the production declaration for reuse, not the test witness.

## Reproduce the capstone

At the repository root, using its `lean-toolchain` and `lake-manifest.json`:

```sh
lake build DomainsTest.Economics.HiddenAction
lake env lean docs/teaching/examples/ContractTheoryCapstone.lean
```

The client imports one module, constructs no substitute definitions, and checks both sides of each bonus threshold. In particular it derives `¬project.StrictlyImplements (bonus 2) true`; changing that conclusion to strict implementation is not a passing capstone.

## Parameterized and cross-unit exercises

The [extensions client](examples/ContractTheoryExtensions.lean) uses namespace `ContractTheory.Extensions`:

- Week 4: `exercise04_revealedPaymentGains`, `exercise04_sameLaw_higherCost_not_bestResponse`.
- Week 5: `exercise05_fairCoin_weak_iff`, `exercise05_fairCoin_strict_iff` (cost at versus below one half); `exercise05_equalCost_match_not_sufficient` (one equal-cost rival does not exclude a cheaper one).
- Weeks 7–8: `exercise07_projectHalfShare`, `exercise08_binaryThresholds`, `exercise08_minimumPayment`, `exercise08_zeroCost`.
- Weeks 13–14: `exercise13_repeatedThresholdProfit`, `exercise14_singleAgentBundleProfit`.

Check it separately after building the relevant production and test modules:

```sh
lake build DomainsTest.Economics.HiddenAction DomainsTest.Economics.AdditiveContracts Domains.Economics.BinaryContracts Domains.Economics.ImplementableAction
lake env lean docs/teaching/examples/ContractTheoryExtensions.lean
```

## Reuse boundaries

The two-type course uses the original [screening declarations](../../Domains/Economics/Screening.lean), not new definitions of menu feasibility constraints. Implementability uses the matrix alternative `Matrix.exists_nonneg_mulVec_le_iff`. Minimum-payment attainment uses `strong_linear_programming_duality_of_fintype` and `weak_linear_programming_duality_of_fintype` in `MathlibExt.Analysis.Convex.LPDuality`, so rows and columns keep their original finite types. The team game uses `MathlibExt.GameTheory.StrategicGame.IsNash`.

At the revision used to design this course, [EconCSLib](https://github.com/gametheoryinlean/EconCSLib/tree/7cf3a05abbad108bdda61e018444aa58995e47cc) used Lean 4.30, while Atlas used Lean 4.36. EconCSLib's direct mechanisms map reported types to outcomes; a hidden-action wage maps observed outcomes to transfers, not effort reports to allocations. Its lottery and auction files are useful comparisons, not imported proofs in this course. No extra package dependency is needed.

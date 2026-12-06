# Week 14: Capstone and reproducibility

**Goal.** Rerun both halves of the course as a client of the Lean library: compute the running examples, apply the general theorems to them, and add negative controls that fail when a hypothesis is removed. Explain in writing where the EF1 proofs stop short of EFX.

**Prerequisites.** Weeks 1–13. Basic Lean: `import`, `example`, `theorem`, `decide`, `norm_num`, `fin_cases`, `#check` and `#print axioms`. Students without Lean may submit the mathematical parts with a classmate's runnable file and their own commentary.

## Student workspace and worked reference

[`FairDivision.lean`](../examples/FairDivision.lean) is the **worked reference**, not the file to submit. Its sections before `FurtherChecks` illustrate how to import the library. They use the production modules `RoundRobin`, `TwoAgentEFX`, `MaxNashWelfareSource`, `RentalHarmony` and `WalrasianWelfare`, and public fixtures from the `PositiveGoods`, `DraftExercises`, `CakeDivisionExercises`, `SelfridgeConway` and `RentalHarmony` test modules:

- the split under the heavy, unit and with-zero profiles: `heavy_removals`, `heavy_isEF1_not_isEFX`, `units_isEFX_not_isEF_not_isProportional`, `zero_isEFXPositive_not_isEFX` (weeks 2–4);
- the one-good economy in which the source MNW rule may give the good to the agent who values it at `1`, which the one-stage rule never selects: `twoStageGap_isSourceMaxNashWelfareFor`, `twoStageGap_not_isMaxNashWelfare` (week 6);
- cut and choose on the plateau cutter with the strict chooser: the half-cut `1/4` (`cutter_halfCut`), the allocation (`cutAndChoose_strict`), the cross-values `1/2, 1/2, 3/8, 5/8` (`strict_crossValues`) and the four envy inequalities (`strict_envy_inequalities`) (week 10);
- a three-agent run with a strict trim, checked by `runB_isLegal` and `runB_fair`, followed by the general every-run envy guarantee (week 12);
- the two-room rent at prices `(7/10, 3/10)` for threshold tenants `4/5` and `3/5`, proved directly from `mem_priceSimplex` and `thresholdDemand` (week 13).

A teaching client may import test modules; production modules must not. From the repository root, build the imported modules (the default `lake build` does **not** include the test library), then run the reference:

```sh
lake build +MathlibExtTest.GameTheory.FairDivision.PositiveGoods \
  +MathlibExtTest.GameTheory.FairDivision.DraftExercises \
  +MathlibExtTest.GameTheory.FairDivision.CakeDivisionExercises \
  +MathlibExtTest.GameTheory.FairDivision.SelfridgeConway \
  +MathlibExtTest.GameTheory.FairDivision.RentalHarmony \
  +MathlibExt.GameTheory.FairDivision.RoundRobin \
  +MathlibExt.GameTheory.FairDivision.TwoAgentEFX \
  +MathlibExt.GameTheory.FairDivision.MaxNashWelfareSource \
  +MathlibExt.GameTheory.MechanismDesign.WalrasianWelfare
lake env lean docs/teaching/examples/FairDivision.lean
```

## The assignment

Start a new `Capstone.lean` with the imports and `open` declarations from the worked reference. Do **not** copy `section FurtherChecks`: it is the instructor's answer key for A–D. Write your own named theorems and proof terms for A–D, then compare them with the key. End your file with `#print axioms` for each named theorem. No axioms, or a subset of `propext`, `Classical.choice` and `Quot.sound`, is expected; `sorryAx` is not a solution.

**A. Indivisible goods.**
1. Prove the week 5.1 draft EF1 **from** `IsRoundRobinDraft.isEF1` applied to `legal` (in `DraftExercises`), and prove by computation that it is not EFX₀.
2. Use `exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal` to state, for the heavy profile on the split's goods, that some completed source MNW allocation exists and every one is EF1 and PO. Keep the general theorem and the instance in separate declarations.
3. Prove that the split under the heavy profile is not EF.

**B. Cake.**
4. Add the tie chooser of week 10 and reproduce its cross-values from `cutAndChoose_tie` and `tie_crossValues`.
5. State envy-freeness of the strict-chooser allocation twice: once from `cutAndChoose_isEnvyFree`, once from `strict_isEnvyFree`. Explain in a comment what each proof depends on.
6. Apply `isEnvyFree_selfridgeConway` and `Run.card_cutPoints_le` to an arbitrary profile `V : Fin 3 → RWValuation`.

**C. Prices and rent.**
7. Apply `IsWalrasian.sum_le` to an arbitrary Walrasian equilibrium and an arbitrary allocation of disjoint bundles.
8. Apply `exists_prices_perm_mem_demand` to the threshold tenants with thresholds `1/3` and `2/3`.

**D. Negative controls.** Each control removes one hypothesis and proves that the conclusion fails.
9. *Nonnegativity.* One agent and one good worth `−1`: no allocation is EF1 (the only bundle must lose its only good when compared with itself). So `ef1_existence` needs its nonnegativity hypothesis.
10. *A nonempty agent type.* With no agents and one good there is no allocation at all, so existence fails without `[Nonempty ι]`.
11. *Total value on the cake.* From the definitions, prove that giving both agents the empty set is envy-free and not proportional. For the second assertion, specialize proportionality to agent `0`.
12. *Market clearing.* Build a one-bidder, one-item market: the item is worth `1`, is priced at `2`, and remains unsold. Prove that the bidder demands the empty bundle, prices are nonnegative and bundles disjoint, but clearing fails and selling the item would strictly increase welfare. This is a small version of week 7.3(a); define it locally rather than importing private test fixtures.
13. *Miserliness and closedness.* Use `constFavorite_no_harmony` with `constFavorite_not_miserly`, and `openSwitch_not_closed`.

**E. Write-up (at most two pages).** For each of the three EF1 proofs (envy-cycle elimination, round robin, maximum Nash welfare), name the good the proof removes. EFX requires the inequality for *every* removed good, and none of the three arguments controls the observer's least valuable one. Use the heavy split and the week 5.1 draft as witnesses. Conclude with the state of the EFX question on 4 December 2026 from week 8, with no claim beyond its table.

## Grading

| Part | Weight | Full credit needs |
|---|---|---|
| A | 25% | every statement proved; general theorems applied, not re-proved |
| B | 20% | exact values from Lean declarations, both proofs of 5 |
| C | 10% | each application type-checks with the hypotheses discharged |
| D | 30% | every control proves the failure; omitting a hypothesis without proving the failure earns nothing |
| E | 15% | the removed good named for each proof, with a witness |

## Worked solutions

**A.1.** `outcome` in `DraftExercises` already combines `legal.isEF1` with the bundles `{0, 1}` and `{2}`. Not EFX₀: agent `1` removing good `1` from `{0, 1}` sees `9 > 4`; with the bundle equalities from `outcome`, `norm_num [bundleValue, weights]` closes the inequality.

**A.2.** The heavy profile is nonnegative, so the packaged theorem applies once `hv : ∀ i g, 0 ≤ heavy i g` is proved by `fin_cases` and `norm_num`. The instance declaration states the conclusion for `heavy` and is proved by the general theorem; nothing about specific allocations is computed.

**A.3.** EF fails at agent `0` looking at agent `1`: `v₀({0, 2}) = 4 > 1 = v₀({1})`. Apply the EF hypothesis to `0 1` and simplify with the bundles of the split.

**B.4.** `cutAndChoose_tie` gives the pieces `[0, 1/4]` to the chooser and `(1/4, 1]` to the cutter; `tie_crossValues` gives all four values `1/2`.

**B.5.** `cutAndChoose_isEnvyFree ![cutter, strictChooser]` depends only on the protocol and holds for every pair of valuations; `strict_isEnvyFree` is derived from the four computed numbers. The first would survive a change of chooser; the second would have to be recomputed.

**B.6.** Both are direct applications: `isEnvyFree_selfridgeConway` for the given profile, and `Run.card_cutPoints_le` for `canonicalRun` of it (or any run). The point is that the three-agent guarantee needs no instance.

**C.7.** Apply `IsWalrasian.sum_le` to the equilibrium hypothesis and the disjointness hypothesis `Set.univ.PairwiseDisjoint B`. No hypothesis on `v i ∅` is needed.

**C.8.** Discharge nonemptiness, closedness and miserliness with `thresholdDemand_nonempty`, `thresholdDemand_closed` and `thresholdDemand_miserly` (thresholds strictly between `0` and `1`). The `RentalHarmony` tests contain this instance; at equal prices the first tenant takes room `1` and the second room `0`.

**D.9.** With `ι = γ = Unit` and `v = fun _ _ => −1`, every allocation gives the agent `{()}`; EF1 for the pair `(i, i)` needs a `g` with `v(∅) ≤ v({()})`, that is `0 ≤ −1`. So `¬ ∃ A, IsEF1 v A`.

**D.10.** An allocation is a function `Unit → Empty`, and none exists; so `¬ ∃ A : Unit → Empty, IsEF1 v A` for any `v`.

**D.11.** For any two valuations both envy comparisons on empty pieces reduce to `0 ≤ 0`. Proportionality at agent `0` would require `1/2 ≤ 0`. This proof uses the definitions, not a test-module declaration.

**D.12.** The two possible bundles are empty and the singleton, with utilities `0` and `1 − 2 = −1`. The empty bundle is demanded, but the unsold item's positive price contradicts `IsWalrasian.unallocated_price_eq_zero`. Giving the item to the bidder raises welfare from `0` to `1`. Compare `unsoldMarketControl` and `unsoldLosesWelfare` in the worked client.

**D.13.** `constFavorite_no_harmony` shows no price and permutation work; `constFavorite_not_miserly` shows the missing hypothesis. `openSwitch_not_closed` derives non-closedness from `exists_prices_perm_mem_demand` and the failure of harmony.

**E.** Envy-cycle elimination removes the last good given to a source; round robin removes the rival's first pick. The maximum Nash welfare exchange proof chooses a ratio-maximizing good in its positive-denominator case (week 6 treats zero utilities separately). On the heavy split the EF1 witness is good `0` (removing good `2` leaves envy); in the week 5.1 draft the witness is good `0` (removing good `1` leaves agent `1` comparing `9` with `4`). On 4 December 2026 complete EFX is known for two agents with monotone valuations, three additive agents, and four additive agents with at most nine goods; it can fail for three agents with eight goods under weighted-coverage valuations; and unrestricted exact existence for nonnegative additive valuations remains open. Complete approximations (`α ≈ 0.647799`) and exact partial allocations with charity give two different guarantees.

## Declaration map

| Week | Result | Declarations | Module |
|---|---|---|---|
| 1–2 | Bundles, values, monotonicity | `bundle`, `bundleValue`, `value`, `monotone_bundleValue` | [`Indivisible`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean) |
| 3 | EF ⇒ PROP; exact EF can be impossible | `IsEF.isProportional`, `not_isEF_singleGood` | [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean), [`SingleGoodEnvy`](../../../MathlibExt/GameTheory/FairDivision/SingleGoodEnvy.lean) |
| 4 | EF ⇒ EFX₀ ⇒ EFX₊ ⇒ EF1 | `isEF_to_isEFX`, `isEFX_to_isEF1`, `IsEFX.isEFXPositive`, `IsEFXPositive.isEF1` | [`Indivisible`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean) |
| 5 | Draft exists; every draft is EF1; EF1 for monotone valuations | `exists_roundRobinDraft`, `IsRoundRobinDraft.isEF1`, `ef1_existence`, `envyCycleElimination_allRuns` | [`RoundRobin`](../../../MathlibExt/GameTheory/FairDivision/RoundRobin.lean), [`Indivisible`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), [`EnvyCycleElimination`](../../../MathlibExt/GameTheory/FairDivision/EnvyCycleElimination.lean) |
| 6 | MNW exists, is EF1 and PO, both rules | `exists_isMaxNashWelfare`, `isParetoOptimal_of_isMaxNashWelfare`, `isEF1_of_isMaxNashWelfare`, `exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal` | [`MaxNashWelfare`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfare.lean), [`MaxNashWelfareEF1`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareEF1.lean), [`MaxNashWelfareSource`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareSource.lean) |
| 7 | Integral optimality; LP optimality with nonnegative empty-bundle values | `IsWalrasian.firstWelfareTheorem`, `IsWalrasian.primalObjective_le`, `IsWalrasian.isGreatest_primalObjective`, `IsWalrasian.sum_le` | [`WalrasianWelfare`](../../../MathlibExt/GameTheory/MechanismDesign/WalrasianWelfare.lean) |
| 8 | Complete EFX₀ for no more goods than agents, and for two additive agents | `exists_isEFX_of_card_le`, `IsSortedGreedyCut.isEFX_cutChooseAlloc`, `exists_isEFX_fin_two` | [`PositiveGoods`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean), [`TwoAgentEFX`](../../../MathlibExt/GameTheory/FairDivision/TwoAgentEFX.lean) |
| 9 | Least cut point | `RWValuation.existsUnique_isLeast_cut`, `RWValuation.cut_spec` | [`RobertsonWebb`](../../../MathlibExt/GameTheory/FairDivision/RobertsonWebb.lean) |
| 10 | Cut and choose is EF and PROP | `cutAndChoose_isEnvyFree`, `cutAndChoose_isProportional` | [`CutAndChoose`](../../../MathlibExt/GameTheory/FairDivision/CutAndChoose.lean) |
| 11–12 | Selfridge–Conway | `Run.IsLegal.isCakePartition_allocation`, `Run.IsLegal.isEnvyFree_allocation`, `Run.IsLegal.isProportional_allocation`, `Run.card_cutPoints_le`, `exists_isLegal`, `selfridgeConway` | [`SelfridgeConway`](../../../MathlibExt/GameTheory/FairDivision/SelfridgeConway.lean) |
| 13 | Rental harmony | `exists_prices_perm_mem_demand` | [`RentalHarmony`](../../../MathlibExt/GameTheory/FairDivision/RentalHarmony.lean) |

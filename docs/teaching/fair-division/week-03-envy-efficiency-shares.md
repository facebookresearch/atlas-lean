# Week 3: Envy-freeness, efficiency and proportional shares

**Goal.** State envy-freeness (EF), Pareto optimality (PO) and proportionality (PROP) as inequalities, compute them on small instances, and prove that a complete envy-free allocation with additive valuations is proportional. Learn why exact envy-freeness is often impossible for indivisible goods.

**Prerequisites.** Weeks 1–2, in particular the double-sum identity of week 1.

## Definitions

For additive valuations `v` and a complete allocation `A` with `n` agents:

- **EF:** for all agents `i, j`, `vᵢ(Aⱼ) ≤ vᵢ(Aᵢ)`. Agent `i` *envies* `j` when the inequality is strict the other way.
- **PO:** no allocation `B` has `vᵢ(Bᵢ) ≥ vᵢ(Aᵢ)` for every `i` with at least one strict inequality.
- **PROP:** for every `i`, `vᵢ(M) ≤ n · vᵢ(Aᵢ)`, where `M` is the set of all goods. This is "at least a `1/n` share" written without division, which also makes the case of no agents vacuous.

Lean: `IsEF`, `IsParetoOptimal` and `IsProportional` in [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean). For the notions see W. Thomson, *Introduction to the Theory of Fair Allocation*, Handbook of Computational Social Choice (2016), Chapter 11, §§11.2–11.3, and Bouveret, Chevaleyre and Maudet (2016), §12.2.

## Main results

**Exact envy-freeness can be impossible.** If two agents both value a single good strictly positively, no allocation of that good is envy-free: whoever receives nothing compares `0` with a positive number. Lean theorem: `not_isEF_singleGood` in [`SingleGoodEnvy.lean`](../../../MathlibExt/GameTheory/FairDivision/SingleGoodEnvy.lean), following the single-good example in §1 of Caragiannis et al., *The Unreasonable Fairness of Maximum Nash Welfare* (ACM TEAC 7(3), 2019). Its proof uses the sum form of envy-freeness, `isEF_iff_sum_ite_le` in [`EnvyFreeBundleValue.lean`](../../../MathlibExt/GameTheory/FairDivision/EnvyFreeBundleValue.lean).

**EF implies PROP for complete additive allocations.** Fix agent `i`. Summing `vᵢ(Aⱼ) ≤ vᵢ(Aᵢ)` over all `n` agents `j` gives `∑ⱼ vᵢ(Aⱼ) ≤ n · vᵢ(Aᵢ)`. By the double-sum identity of week 1, the left side is `vᵢ(M)`. No sign condition on the weights is needed; completeness is. Lean theorem: `IsEF.isProportional` in [`PositiveGoods.lean`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean).

**Proof intuition.** EF compares agent `i` with each other agent separately; PROP compares `i` with the whole. Adding the `n` comparisons turns the first into the second, but only because the bundles add up to everything.

## Exercises

**3.1 (warm-up).** On the split (`A₀ = {1}`, `A₁ = {0, 2}`), decide EF and PROP under each of the heavy `(3, 1, 1)`, unit `(1, 1, 1)` and with-zero `(3, 1, 0)` profiles. Then show that when two agents have *identical* additive valuations, every complete allocation is Pareto optimal. What does this say about PO as a fairness notion?

**3.2 (application).** Under the heavy profile, list the values of all eight complete allocations of goods `0, 1, 2` to agents `0, 1`. Show that none is envy-free and none is proportional. Which Lean theorem gives the same conclusion for a single good, and what extra work does the three-good case need?

**3.3 (challenge).** (a) Prove EF ⇒ PROP for complete additive allocations. (b) Give a partial allocation that is envy-free but not proportional, and point to the step of (a) that fails. (c) With three agents, give a complete additive allocation that is proportional but not envy-free. (d) Prove that for two agents and a complete additive allocation, PROP implies EF.

## Worked solutions

**3.1.** Agent `0` values its bundle at `1` and agent `1`'s at `4`, `2`, `3` in the three profiles (week 2), so agent `0` envies in all three and none is EF. Agent `1` values its own bundle at `4`, `2`, `3` and agent `0`'s at `1`, so agent `1` is content. PROP for agent `0` needs `v₀(M) ≤ 2 · 1 = 2`, and `v₀(M)` is `5`, `3`, `4`: none of the three is proportional. Lean example for the unit row: `units_isEFX_not_isEF_not_isProportional` in the [`PositiveGoods` tests](../../../MathlibExtTest/GameTheory/FairDivision/PositiveGoods.lean). The heavy and with-zero rows are checked by hand.

*Identical valuations:* if both agents use the same additive `v`, then `v(B₀) + v(B₁) = v(M)` for every complete `B`. An allocation that weakly improves both and strictly improves one would raise this sum above `v(M)`, which is impossible. Every allocation is PO, including the one that gives everything to one agent, so PO alone says nothing about fairness. Checked by hand.

**3.2.** Write an allocation as the bundle of agent `0`; agent `1` gets the rest. Bundle values (same for both agents) are `∅: 0`, `{0}: 3`, `{1}: 1`, `{2}: 1`, `{0, 1}: 4`, `{0, 2}: 4`, `{1, 2}: 2`, `{0, 1, 2}: 5`. The eight allocations give the value pairs `(0, 5)`, `(3, 2)`, `(1, 4)`, `(1, 4)`, `(4, 1)`, `(4, 1)`, `(2, 3)`, `(5, 0)`. With identical valuations, EF means `v(A₀) = v(A₁) = 5/2`, and PROP means both are at least `5/2`; no bundle is worth exactly `5/2` and no pair has both entries at least `5/2`. `not_isEF_singleGood` handles one good with any positive values; three goods need the enumeration above (or the observation that all values are integers while `5/2` is not). Checked by hand.

**3.3.** (a) As in the main result; this is `IsEF.isProportional`. (b) Two agents, one good worth `1` to both, left unassigned. Both bundles are empty, so every EF inequality is `0 ≤ 0`, but PROP needs `1 ≤ 2 · 0`. In (a), the double-sum step fails: the bundles sum to `0`, not to `vᵢ(M) = 1`. (c) Goods `a, b, c` and agents `0, 1, 2`, with `A₀ = {a}`, `A₁ = {b}`, `A₂ = {c}`. Agent `0` has weights `(1, 0, 2)`; agents `1` and `2` have `(1, 1, 1)`. Each agent's total is `3` and each values its own bundle at `1`, so PROP holds with equality. Agent `0` values `A₂` at `2 > 1`: not EF. (d) For agent `i` with other agent `j`, `vᵢ(Aᵢ) + vᵢ(Aⱼ) = vᵢ(M) ≤ 2 vᵢ(Aᵢ)`, so `vᵢ(Aⱼ) ≤ vᵢ(Aᵢ)`. Parts (b)–(d) are checked by hand; the cake analogue of (d) is a Lean theorem in week 10.

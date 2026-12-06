# Week 13: Rental harmony

**Goal.** State Su's rental harmony theorem with all of its hypotheses, prove the two-tenant case from the intermediate value theorem, see each hypothesis fail on a small example, and follow the fixed-point proof that Lean uses.

**Prerequisites.** Weeks 9–12 for the style of argument; closed and compact sets in `ℝⁿ`; the standard simplex `Δ = {p ∈ ℝⁿ : p ≥ 0, ∑ pⱼ = 1}`; doubly stochastic matrices. This week is not a cake problem: an outcome is a price vector and a permutation assigning rooms to tenants.

## The theorem

`n ≥ 1` tenants share a house with `n` rooms and total rent `1` (any positive total can be rescaled). A price vector is a point `p ∈ Δ`, with `pⱼ` the rent of room `j`. At each `p`, each tenant `i` has a set `Dᵢ(p)` of rooms it considers best. Assume:

1. **Some room is best:** `Dᵢ(p)` is nonempty for every `i` and `p ∈ Δ`.
2. **Closed preferences:** for every tenant `i` and room `j`, `{p ∈ Δ : j ∈ Dᵢ(p)}` is closed.
3. **Miserly tenants:** if some room is free at `p`, every room in `Dᵢ(p)` is free.

**Rental Harmony Theorem** (F. E. Su, *Rental Harmony: Sperner's Lemma in Fair Division*, American Mathematical Monthly 106(10), 1999, 930–942, §§6–7). Under 1–3 there are a price vector `p ∈ Δ` and a permutation `σ` with `σ(i) ∈ Dᵢ(p)` for every tenant `i`. Nobody would rather swap.

**Lean.** In [`RentalHarmony.lean`](../../../MathlibExt/GameTheory/FairDivision/RentalHarmony.lean) (namespace `MathlibExt.GameTheory.FairDivision.RentalHarmony`): the price simplex `priceSimplex` with `mem_priceSimplex`, `convex_priceSimplex` and `isCompact_priceSimplex`; the theorem `exists_prices_perm_mem_demand` for any nonempty finite type of rooms; and `exists_perm_pos_of_doublyStochastic`, a doubly stochastic matrix has a permutation inside its support.

## Proof

**Su's route.** Triangulate `Δ` finely and give each vertex an owner so that every small simplex has one vertex owned by each tenant; each owner labels its vertex with a room it finds best there. Miserliness controls the labels on the boundary, a Sperner-type argument produces a small simplex with all labels and all owners, and refining the triangulation gives, by compactness and closed preferences, a limit price where the labels form a matching.

**The Lean route.** The proof applies Kakutani's fixed-point theorem (`exists_mem_self` in [`KakutaniFixedPoint.lean`](../../../MathlibExt/Analysis/Convex/KakutaniFixedPoint.lean)), which the library derives from Brouwer's theorem and so from the Sperner-based KKM lemma (`kkm_lemma` in [`KKM.lean`](../../../MathlibExt/Analysis/Convex/KKM.lean)). A state is a pair `(p, M)`: a price vector and a row-stochastic matrix whose row `i` is tenant `i`'s mixed choice of room. The correspondence sends `(p, M)` to all `(q, N)` where each row `Nᵢ` is supported on `Dᵢ(p)` and `q` is supported on the rooms of largest total demand `∑ᵢ Mᵢⱼ`; closed preferences make its graph closed. At a fixed point, a free room would make every paid room demanded by nobody (miserliness) while still having the largest demand, which is impossible because total demand is `n`. So every room has positive price, every room has the largest demand, all column sums are `1`, and `M` is doubly stochastic with support inside the best-room sets. Birkhoff's theorem (`exists_perm_pos_of_doublyStochastic`) then gives the permutation.

The theorem concludes with a *matching*. Showing that each room is wanted by *someone* is not enough; in the Lean proof the doubly stochastic matrix is what turns "every room is in demand" into a permutation.

## Exercises

**13.1 (warm-up).** Two rooms `0` and `1`; room `0` costs `p` and room `1` costs `1 − p`. Tenant `0` values the rooms at `0.8` and `0.2` and tenant `1` at `0.6` and `0.4`; each prefers the room with the larger value minus rent. Find each tenant's preference sets, check hypotheses 1–3, and find every envy-free price with its assignment.

**13.2 (application).** (a) Both tenants always want room `0` only, whatever the prices. Show that no envy-free outcome exists and name the hypothesis that fails. (b) Both tenants want room `0` exactly when its price is below `1/2` and room `1` otherwise. Show that no envy-free outcome exists and name the hypothesis that fails. (c) Two identical tenants value room `0` at `2` and room `1` at `0`, with value-minus-rent preferences. Find the rent split that makes them indifferent. Is it in `Δ`? Is this a counterexample to the theorem?

**13.3 (challenge).** (a) Prove the theorem for two tenants using only hypotheses 1–3 and the fact that a nonempty closed subset of `[0, 1]` has a maximum. (b) Three tenants with value-minus-rent preferences and room values A: `(1/2, 3/10, 1/5)`, B: `(2/5, 2/5, 1/5)`, C: `(3/5, 1/5, 1/5)`. Verify that the prices `(21/40, 13/40, 3/20)` with A in room `2`, B in room `1` and C in room `0` are envy-free with strict preferences. Show that tenant C is not miserly, and say what this means for the theorem.

## Worked solutions

**13.1.** Tenant `0` prefers room `0` iff `0.8 − p ≥ 0.2 − (1 − p)`, i.e. `p ≤ 0.8`, and room `1` iff `p ≥ 0.8`. Tenant `1` prefers room `0` iff `p ≤ 0.6`, room `1` iff `p ≥ 0.6`. All four sets are closed intervals covering `[0, 1]` for each tenant. A room is free only at `p = 0` (room `0` free; both prefer only room `0`) and `p = 1` (room `1` free; both prefer only room `1`): miserly. Envy-free outcomes: tenant `0` in room `0` and tenant `1` in room `1` needs `0.6 ≤ p ≤ 0.8`; the other assignment needs `p ≤ 0.6` and `p ≥ 0.8`, impossible. At `p = 0.7` each tenant's surplus is `0.1`. Lean: these are threshold tenants with thresholds `4/5` and `3/5` (`thresholdDemand` in the [`RentalHarmony` tests](../../../MathlibExtTest/GameTheory/FairDivision/RentalHarmony.lean), with `thresholdDemand_nonempty`, `thresholdDemand_closed`, `thresholdDemand_miserly`), and the capstone file [`FairDivision.lean`](../examples/FairDivision.lean) checks that `p = (7/10, 3/10)` with the identity assignment is a solution. The full interval `[0.6, 0.8]` is checked by hand.

**13.2.** (a) Any assignment puts one tenant in room `1`, which it never finds best. At prices `(1, 0)` room `1` is free but both tenants want only the paid room `0`: miserliness fails; nonemptiness and closedness hold. Lean examples: `constFavorite`, `constFavorite_no_harmony`, `constFavorite_not_miserly`. (b) Putting tenant `0` in room `0` and tenant `1` in room `1` needs room `0`'s price below `1/2` and at least `1/2`; the other assignment the same. Nonemptiness and miserliness hold, so by the theorem some best-room set is not closed: `{p : room 0 is best} = {p₀ < 1/2}` is open at the switch. With the closure, both tenants are indifferent at `p₀ = 1/2` and that price works. Lean examples: `openSwitch`, `openSwitch_no_harmony`, `openSwitch_miserly`, `openSwitch_not_closed`. (c) Indifference: `2 − p = 0 − (1 − p)`, so `p = 3/2` and room `1` costs `−1/2`, a subsidy. This is outside `Δ`, so it is not an outcome of the theorem; and inside `Δ` the tenants always strictly prefer room `0` (`2 − p ≥ 1 > 0 ≥ p − 1`), so miserliness fails at `p = 1`. Not a counterexample: a model with negative rents is a different problem. Checked by hand.

**13.3.** (a) Write `Sᵢ` and `Tᵢ` for the prices `p` (of room `0`) at which tenant `i` finds room `0`, respectively room `1`, best: closed, covering `[0, 1]`, with `0 ∈ Sᵢ` and `1 ∈ Tᵢ` by nonemptiness and miserliness. Let `a = max S₀`. If `a = 1`, then `1 ∈ S₀ ∩ T₁`: tenant `0` takes room `0`, tenant `1` room `1`. If `a < 1`, every `p ∈ (a, 1]` is in `T₀`, and `T₀` is closed, so `a ∈ T₀ ∩ S₀`. Since `S₁ ∪ T₁ = [0, 1]`, either `a ∈ T₁` (tenant `0` in room `0`, tenant `1` in room `1`) or `a ∈ S₁` (tenant `0` in room `1`, tenant `1` in room `0`). Checked by hand; the general Lean theorem covers every two-room threshold instance, as an example in the tests shows. (b) Surpluses `value − rent`:

| | room 0 | room 1 | room 2 |
|---|---|---|---|
| A | −1/40 | −1/40 | **1/20** |
| B | −1/8 | **3/40** | 1/20 |
| C | **3/40** | −1/8 | 1/20 |

Each assigned room is the strict maximum of its row, and `21/40 + 13/40 + 3/20 = 1`. At prices `(1/10, 0, 9/10)`, room `1` is free and worth `1/5` to C, while paid room `0` is worth `3/5 − 1/10 = 1/2`: C prefers a paid room, so C is not miserly. The theorem does not apply, yet an envy-free outcome exists: miserliness is sufficient, not necessary. Checked by hand.

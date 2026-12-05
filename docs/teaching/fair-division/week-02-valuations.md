# Week 2: Valuations

**Goal.** Compute additive bundle values, prove that nonnegative weights make an additive valuation monotone, and show that monotone valuations need not be additive.

**Prerequisites.** Week 1; sums over subsets; the definition of a monotone set function (`S ⊆ T` implies `u(S) ≤ u(T)`).

## The model

Agent `i` has a weight `vᵢ(g) ∈ ℝ` for each good. Its **additive** value of a bundle `B` is

  `vᵢ(B) = ∑_{g ∈ B} vᵢ(g)`.

See Bouveret, Chevaleyre and Maudet (2016), §§12.1–12.2.

**Lean.** In [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean), `bundleValue v i B` is this sum and `value v A i` is agent `i`'s value for its own bundle. Lean theorems: the empty bundle is worth zero (`bundleValue_empty`), a singleton is worth its weight (`bundleValue_singleton`), and nonnegative weights make `bundleValue v i` monotone (`monotone_bundleValue` in [`PositiveGoods.lean`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean)).

**Why monotone.** If every weight of agent `i` is nonnegative and `S ⊆ T`, then `vᵢ(T) − vᵢ(S) = ∑_{g ∈ T \ S} vᵢ(g) ≥ 0`. The converse direction fails twice over: a negative weight breaks monotonicity, and a monotone valuation need not be additive at all. Envy-cycle elimination works for any monotone valuation of bundles, `v : N → (Finset M → ℝ)`, not only additive ones ([`EnvyCycleElimination.lean`](../../../MathlibExt/GameTheory/FairDivision/EnvyCycleElimination.lean)).

## Exercises

**2.1 (warm-up).** On the split (`A₀ = {1}`, `A₁ = {0, 2}`), compute what agent `0` thinks each bundle is worth under the heavy `(3, 1, 1)`, unit `(1, 1, 1)` and with-zero `(3, 1, 0)` profiles.

**2.2 (application).** Let `u` on two goods be the unit-demand valuation: `u(S) = 1` if `S` is nonempty and `u(∅) = 0`. Show that `u` is monotone and not additive. Then check the same for the complementary valuation `c(S) = 3` if `S` contains both goods and `c(S) = 0` otherwise.

**2.3 (challenge).** Prove that an additive valuation is monotone if and only if all of its weights are nonnegative. Give the smallest counterexample showing that a negative weight violates monotonicity.

## Worked solutions

**2.1.**

| Profile | `v₀(A₀) = v₀({1})` | `v₀(A₁) = v₀({0, 2})` |
|---|---|---|
| heavy `(3, 1, 1)` | 1 | 3 + 1 = 4 |
| unit `(1, 1, 1)` | 1 | 1 + 1 = 2 |
| with-zero `(3, 1, 0)` | 1 | 3 + 0 = 3 |

Both agents have the same weights in each profile, so agent `1` sees the same numbers. Lean example: `heavy_removals` in the [`PositiveGoods` tests](../../../MathlibExtTest/GameTheory/FairDivision/PositiveGoods.lean) computes the heavy row's own value `1` and the values after removing each good. The other entries in the table are checked here by summation; week 4 certifies the corresponding fairness verdicts.

**2.2.** *Monotone:* the strict inclusions are `∅ ⊂ {x}`, `∅ ⊂ {y}`, `∅ ⊂ {x, y}`, `{x} ⊂ {x, y}` and `{y} ⊂ {x, y}`, with values `0 ≤ 1`, `0 ≤ 1`, `0 ≤ 1`, `1 ≤ 1`, `1 ≤ 1`. *Not additive:* an additive valuation agreeing on singletons would have weights `1` and `1` and give the pair `2 > 1`. Lean example: `capped_monotone_not_additive` in [`DraftExercises.lean`](../../../MathlibExtTest/GameTheory/FairDivision/DraftExercises.lean) proves exactly this (`capped`). For `c`, every value is `0` except the pair, which is `3`, so `c` is monotone; additivity would force both weights to be `c({x}) = c({y}) = 0` and then `c({x, y}) = 0 ≠ 3`. The envy-cycle tests use `c` under the name `pairValue` ([test](../../../MathlibExtTest/GameTheory/FairDivision/EnvyCycleElimination.lean)); its non-additivity is checked by hand. Unit demand is subadditive, `c` superadditive.

**2.3.** (⇐) The difference is a sum of nonnegative weights; this is `monotone_bundleValue`. (⇒) For any good `g`, `∅ ⊆ {g}`, so monotonicity gives `0 = vᵢ(∅) ≤ vᵢ({g}) = vᵢ(g)`. Counterexample: one good with weight `−1`; then `vᵢ({g}) = −1 < 0 = vᵢ(∅)` although `∅ ⊆ {g}`. The (⇒) direction and the counterexample are checked by hand.

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import MathlibExt.GameTheory.NoRegretDynamics
public import MathlibExt.GameTheory.PotentialGame

@[expose] public section

/-! # Weighted atomic congestion games

The finite-player model uses `CongestionGame`'s profiles and finite resource sets per
strategy. The formulas apply in particular to finite strategy sets, but evaluating a
profile does not require enumerating the strategies. Weights are nonnegative reals
(including zero), and delays at nonnegative real loads are arbitrary real numbers.
Social cost sums over the finite union of the selected sets; all other resources
have zero load. With unit weights and the restriction of the weighted latency to
natural loads as the ordinary delay, the loads and both costs specialize to the
ordinary ones.

## References

* Baruch Awerbuch, Yossi Azar and Amir Epstein, *The Price of Routing Unsplittable Flow*,
  SIAM Journal on Computing 42(1) (2013), 160–177, §§2.1–2.2 (load and path latency)
  and Definition 2.4 (aggregate cost). We use resource sets rather than paths and
  charge each player its latency times its weight, so the charges sum to the weighted social
  cost: each resource contributes its load times its latency, and a zero-weight player pays
  nothing even when its latency is nonzero.
-/

namespace MathlibExt.GameTheory.PotentialGame.CongestionGame

open Finset
open scoped NNReal

variable {ι R : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq R]
  (G : CongestionGame ι R S) (w : ι → ℝ≥0) (latency : R → ℝ≥0 → ℝ)

/-- **Weighted resource load.** In a game with finitely many players, sum the nonnegative
weights of the players whose strategy in `s` uses `e`; an unused resource has load zero
(Awerbuch, Azar and Epstein, §2.2, with resource sets in place of paths). -/
def weightedLoad (s : ∀ i, S i) (e : R) : ℝ≥0 :=
  ∑ i with e ∈ G.uses i (s i), w i

/-- **Weighted player cost.** For finitely many players, player `i` pays its weight times
 the sum, over its selected resources, of the real latency at each resource's weighted load.
 This weights the per-player latency in Awerbuch, Azar and Epstein, §2.2. -/
def weightedCost (i : ι) (s : ∀ i, S i) : ℝ :=
  (w i : ℝ) * ∑ e ∈ G.uses i (s i), latency e (G.weightedLoad w s e)

/-- **Weighted social cost.** For finitely many players, sum load times latency at that load
 over the finite union of their selected resource sets. Unused resources contribute zero,
 even if their latency at zero is nonzero (Awerbuch, Azar and Epstein, Definition 2.4,
 specialized to pure profiles). -/
def weightedSocialCost (s : ∀ i, S i) : ℝ :=
  ∑ e ∈ univ.biUnion (fun i => G.uses i (s i)),
    (G.weightedLoad w s e : ℝ) * latency e (G.weightedLoad w s e)

/-- **Weighted load as a sum over players.** For finitely many players, each player adds its
weight to the load of `e` if it selects `e`, and zero otherwise. -/
theorem weightedLoad_eq_sum_ite (s : ∀ i, S i) (e : R) :
    G.weightedLoad w s e = ∑ i, if e ∈ G.uses i (s i) then w i else 0 := by
  rw [weightedLoad, sum_filter]

/-- **Weighted cost as a sum of charges.** For finitely many players, the charge on each
selected resource is the player's weight times the latency at that resource's weighted load. -/
theorem weightedCost_eq_sum (i : ι) (s : ∀ i, S i) :
    G.weightedCost w latency i s =
      ∑ e ∈ G.uses i (s i), (w i : ℝ) * latency e (G.weightedLoad w s e) := by
  rw [weightedCost, mul_sum]

/-- **Weighted social cost over all resources.** When both the player and resource types are
finite, summing load times latency over all resources gives the same social cost as summing
only over the selected resources. -/
theorem weightedSocialCost_eq_sum_resources [Fintype R] (s : ∀ i, S i) :
    G.weightedSocialCost w latency s =
      ∑ e, (G.weightedLoad w s e : ℝ) * latency e (G.weightedLoad w s e) := by
  refine sum_subset (subset_univ _) fun e _ he => ?_
  have hload : G.weightedLoad w s e = 0 := by
    rw [G.weightedLoad_eq_sum_ite]
    exact sum_eq_zero fun i hi => ite_eq_right fun h => he (mem_biUnion.2 ⟨i, hi, h⟩)
  simp [hload]

/-- **Weighted social cost as total player cost.** For finitely many players, the resource
sum equals the sum of their weighted charges, for arbitrary real-valued latencies. -/
theorem weightedSocialCost_eq_sum_weightedCost (s : ∀ i, S i) :
    G.weightedSocialCost w latency s = ∑ i, G.weightedCost w latency i s := by
  simp only [weightedCost_eq_sum, weightedSocialCost]
  rw [sum_comm' (t' := univ.biUnion fun i => G.uses i (s i))
    (s' := fun e => univ.filter fun i => e ∈ G.uses i (s i))]
  · refine sum_congr rfl fun e _ => ?_
    rw [weightedLoad, NNReal.coe_sum, sum_mul]
  · intro i e
    simp only [mem_univ, true_and, mem_filter]
    exact ⟨fun h => ⟨h, mem_biUnion.2 ⟨i, mem_univ _, h⟩⟩, And.left⟩

/-- **Unit weights recover ordinary loads.** With finitely many players, unit weights give
the number of users of each resource, viewed as a nonnegative real. -/
theorem weightedLoad_one (s : ∀ i, S i) (e : R) :
    G.weightedLoad (fun _ => 1) s e = (G.load s e : ℝ≥0) := by
  simp [weightedLoad, load]

/-- **Unit weights recover ordinary player costs.** With finitely many players and weighted
latencies agreeing with the ordinary delays at all natural loads, a player's unit-weight
cost equals its ordinary cost. -/
theorem weightedCost_one (h : ∀ e (n : ℕ), latency e n = G.delay e n) (i : ι)
    (s : ∀ i, S i) : G.weightedCost (fun _ => 1) latency i s = G.cost i s := by
  simp [weightedCost, cost, weightedLoad_one, h]

/-- **Unit weights recover ordinary social cost.** With finitely many players and weighted
latencies agreeing with ordinary delays at all natural loads, the unit-weight resource sum
equals the sum of the ordinary player costs. -/
theorem weightedSocialCost_one (h : ∀ e (n : ℕ), latency e n = G.delay e n) (s : ∀ i, S i) :
    G.weightedSocialCost (fun _ => 1) latency s = NoRegretDynamics.socialCost G.cost s := by
  simp only [weightedSocialCost_eq_sum_weightedCost, weightedCost_one _ _ h,
    NoRegretDynamics.socialCost]

end MathlibExt.GameTheory.PotentialGame.CongestionGame

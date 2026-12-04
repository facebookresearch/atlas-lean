/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EvolutionaryFolkTheoremLyapunovStable
import Domains.Biology.Dynamics.ReplicatorStability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Instances.Matrix

/-!
# Limits of interior orbits are Nash equilibria

For a symmetric matrix game `A` and the replicator equation on the simplex `Δ`, a solution
starting at an interior state that converges as `t → ∞` converges to a Nash equilibrium of `A`.
Against the limit, no pure strategy earns more than the limit itself: such a strategy's
log-frequency would otherwise grow at a uniformly positive rate while staying bounded by one.

## Main results

* `isNash_of_tendsto`: folk theorem (c), the limit of a convergent interior orbit is Nash.

## References

Sources: J. Hofbauer and K. Sigmund, "Evolutionary game dynamics", Bull. Amer. Math. Soc.
(N.S.) 40 (2003) 479–519, §2.3, p. 482 (statement (a)–(d)), eq. (2), p. 481.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

open Matrix Filter Topology
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted
open MathlibExt.Biology.Dynamics.Replicator (continuous_mulVec_fitness meanFitness_mulVec)

/-- **Folk theorem (c)** (Hofbauer and Sigmund 2003, §2.3). For every payoff matrix `A`, if a
solution `x` of the replicator equation starts at an interior state (`x 0 ∈ Δ` and `x 0 i > 0`
for all `i`) and converges to `p` as `t → ∞`, then `p` is a Nash equilibrium of `A`.

Source: Hofbauer and Sigmund (2003), §2.3, p. 482. -/
public theorem isNash_of_tendsto {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    {p : ι → ℝ} (hx : IsReplicatorSolution A x) (hx₀ : x 0 ∈ simplex ι)
    (hpos : ∀ i, 0 < x 0 i) (hlim : Tendsto x atTop (𝓝 p)) : IsNash A p := by
  have hsol := isReplicatorSolution_iff_isSolution_mulVec.mp hx
  have hf := continuous_mulVec_fitness A
  have hmem : ∀ t, 0 ≤ t → x t ∈ simplex ι := fun t ht => hsol.mem_simplex hf hx₀.1 hx₀.2 ht
  have hpos' : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht i => hsol.pos_of_pos hf (hpos i) ht
  have hclosed : IsClosed (simplex ι) := by
    have h := (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ ι).isClosed_range
    have hset : simplex ι =
        Set.range (fun t : Convexity.StdSimplex ℝ ι => (t.weights : ι → ℝ)) := by
      ext y
      simp [simplex, Convexity.StdSimplex.range_toFun_comp_weights]
    rw [hset]
    exact h
  have hev_mem : ∀ᶠ t in atTop, x t ∈ simplex ι :=
    eventually_atTop.mpr ⟨0, fun t ht => hmem t ht⟩
  have hp : p ∈ simplex ι := hclosed.mem_of_tendsto hlim hev_mem
  refine isNash_iff_forall_pure_payoff_le.mpr ⟨hp, fun i => ?_⟩
  by_contra! hi
  let gain := fun y : ι → ℝ => (A *ᵥ y) i - y ⬝ᵥ A *ᵥ y
  let c := gain p / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hi)
  have hcp : c < gain p := half_lt_self (sub_pos.mpr hi)
  have hgain : Continuous gain := ((continuous_apply i).comp hf).sub (continuous_id.dotProduct hf)
  obtain ⟨ε, hε, hnear⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hgain) p hcp
  have hev : ∀ᶠ t in atTop, x t ∈ Metric.ball p ε :=
    eventually_of_mem (hlim (Metric.ball_mem_nhds p hε)) fun t ht => ht
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  let T₁ := max T₀ 0
  have hT₁0 : 0 ≤ T₁ := le_max_right _ _
  have hgrow : ∀ t, T₁ ≤ t → c ≤ gain (x t) := fun t ht =>
    (hnear (hT₀ t ((le_max_left _ _).trans ht))).le
  have hlog (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => Real.log (x u i)) (gain (x t)) t := by
    have hd := (hsol.hasDerivAt i t ht).log (hpos' t ht i).ne'
    rwa [meanFitness_mulVec, mul_div_cancel_left₀ _ (hpos' t ht i).ne'] at hd
  have hbound := (convex_Ici T₁).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => Real.log (x t i))
    (fun t ht => (hlog t (hT₁0.trans ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hlog t (hT₁0.trans (interior_subset ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hlog t (hT₁0.trans (interior_subset ht))).deriv]
      exact hgrow t (interior_subset ht))
  have hxle : ∀ t, 0 ≤ t → x t i ≤ 1 := by
    intro t ht
    calc x t i ≤ ∑ j, x t j :=
          Finset.single_le_sum (fun j _ => (hmem t ht).1 j) (Finset.mem_univ i)
      _ = 1 := (hmem t ht).2
  have hlog_le : ∀ t, 0 ≤ t → Real.log (x t i) ≤ 0 := fun t ht =>
    Real.log_nonpos (hpos' t ht i).le (hxle t ht)
  let T := (1 - Real.log (x T₁ i)) / c
  have hT : 0 ≤ T := div_nonneg (by linarith [hlog_le T₁ hT₁0]) hc.le
  have hcT : c * T = 1 - Real.log (x T₁ i) := by
    dsimp only [T]
    field_simp
  have hgrowth := hbound T₁ le_rfl (T₁ + T) (le_add_of_nonneg_right hT)
    (le_add_of_nonneg_right hT)
  rw [add_sub_cancel_left, hcT] at hgrowth
  linarith [hlog_le (T₁ + T) (add_nonneg hT₁0 hT)]

end WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted

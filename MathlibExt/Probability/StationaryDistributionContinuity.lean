/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Continuity of a unique stationary distribution

Let `P x` be square matrices indexed by a finite type `S` that depend on a parameter `x` of a
topological space, with entries continuous at a point `x₀`. If `κ x` is a probability vector
(`κ x ≥ 0`, `∑_s κ x s = 1`) with `κ x ᵥ* P x = κ x` for every `x`, and `κ x₀` is the only
probability vector fixed by `P x₀`, then `κ x` tends to `κ x₀` as `x` tends to `x₀`. For a family
of row-stochastic matrices, `κ x` is a stationary distribution of the chain with transition matrix
`P x`.

## Main results

* `MathlibExt.Probability.tendsto_stationary_of_unique`: under the hypotheses above, `κ x` tends
  to `κ x₀` as `x` tends to `x₀`.
-/

@[expose] public section

open Filter Topology Matrix

namespace MathlibExt.Probability

/-- **Stationary vectors of matrices continuous at `x₀` tend to the unique one at `x₀`.** Let `X`
be a topological space, `S` a finite type, `P x` a square matrix indexed by `S` for each `x : X`,
with every entry `x ↦ P x s t` continuous at `x₀`, and `κ x` a vector with `κ x s ≥ 0`,
`∑_s κ x s = 1` and `κ x ᵥ* P x = κ x` for every `x`. If every vector `v` with `v ≥ 0`,
`∑_s v s = 1` and `v ᵥ* P x₀ = v` equals `κ x₀`, then `κ x` tends to `κ x₀` as `x` tends to `x₀`.

Source: derived here. -/
theorem tendsto_stationary_of_unique {X S : Type*} [TopologicalSpace X] [Fintype S]
    {P : X → Matrix S S ℝ} {x₀ : X} (hP : ∀ s t, ContinuousAt (fun x => P x s t) x₀)
    {κ : X → S → ℝ} (hκ0 : ∀ x s, 0 ≤ κ x s) (hκ1 : ∀ x, ∑ s, κ x s = 1)
    (hκP : ∀ x, κ x ᵥ* P x = κ x)
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P x₀ = v → v = κ x₀) :
    Tendsto κ (𝓝 x₀) (𝓝 (κ x₀)) := by
  let K : Set (S → ℝ) := {v | (∀ s, 0 ≤ v s) ∧ ∑ s, v s = 1}
  have hK : IsCompact K := by
    have hc := isCompact_range (continuous_pi fun i : S =>
      Convexity.StdSimplex.continuous_weights_apply ℝ i)
    convert hc using 1
    ext y
    simp [K, Convexity.StdSimplex.range_toFun_comp_weights]
  -- A cluster point `y` of `κ` at `x₀` is fixed by `P x₀`: otherwise `v ᵥ* M ≠ v` near
  -- `(y, P x₀)`, while `κ x ᵥ* P x = κ x` for `x` near `x₀` with `κ x` near `y`.
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun x => ⟨hκ0 x, hκ1 x⟩) ?_
  rintro y ⟨hy0, hy1⟩ hy
  refine huniq y hy0 hy1 (by_contra fun hne => ?_)
  have hPt : Tendsto P (𝓝 x₀) (𝓝 (P x₀)) :=
    tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun t => hP s t
  have hopen : IsOpen {p : (S → ℝ) × Matrix S S ℝ | p.1 ᵥ* p.2 ≠ p.1} :=
    isOpen_ne_fun (continuous_fst.matrix_vecMul continuous_snd) continuous_fst
  obtain ⟨U, hU, V, hV, hUV⟩ :=
    mem_nhds_prod_iff.mp (hopen.mem_nhds (show (y, P x₀) ∈ _ from hne))
  obtain ⟨x, hxU, hxV⟩ := ((mapClusterPt_iff_frequently.mp hy U hU).and_eventually (hPt hV)).exists
  exact hUV (Set.mk_mem_prod hxU hxV) (hκP x)

end MathlibExt.Probability

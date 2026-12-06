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
import Mathlib.Topology.Sequences

/-!
# Continuity of a unique stationary distribution

Let `P x` be square matrices indexed by a finite type `S` that depend on a parameter `x` of a
first-countable space, with entries continuous at a point `x₀`. If `κ x` is a probability vector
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

/-- **A stationary distribution that is unique at `x₀` is continuous at `x₀`.** Let `X` be a
first-countable topological space, `S` a finite type, `P x` a square matrix indexed by `S` for
each `x : X`, with every entry `x ↦ P x s t` continuous at `x₀`, and `κ x` a vector with
`κ x s ≥ 0`, `∑_s κ x s = 1` and `κ x ᵥ* P x = κ x` for every `x`. If every vector `v` with
`v ≥ 0`, `∑_s v s = 1` and `v ᵥ* P x₀ = v` equals `κ x₀`, then `κ x` tends to `κ x₀` as `x`
tends to `x₀`.

Source: derived here. -/
theorem tendsto_stationary_of_unique {X S : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [Fintype S] {P : X → Matrix S S ℝ} {x₀ : X} (hP : ∀ s t, ContinuousAt (fun x => P x s t) x₀)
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
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, ⟨hy0, hy1⟩, φ, hφ, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => κ (ns n)) fun n => ⟨hκ0 _, hκ1 _⟩
  have hns' : Tendsto (fun n => ns (φ n)) atTop (𝓝 x₀) := hns.comp hφ.tendsto_atTop
  have hcoord (s : S) : Tendsto (fun n => κ (ns (φ n)) s) atTop (𝓝 (y s)) :=
    ((continuous_apply s).tendsto y).comp hlim
  have hstat : y ᵥ* P x₀ = y := by
    funext t
    have h1 : Tendsto (fun n => (κ (ns (φ n)) ᵥ* P (ns (φ n))) t) atTop
        (𝓝 ((y ᵥ* P x₀) t)) := by
      simp only [vecMul, dotProduct]
      exact tendsto_finsetSum _ fun s _ => (hcoord s).mul ((hP s t).tendsto.comp hns')
    have h2 : Tendsto (fun n => (κ (ns (φ n)) ᵥ* P (ns (φ n))) t) atTop (𝓝 (y t)) := by
      simp only [hκP]
      exact hcoord t
    exact tendsto_nhds_unique h1 h2
  refine ⟨φ, ?_⟩
  rw [← huniq y hy0 hy1 hstat]
  exact hlim

end MathlibExt.Probability

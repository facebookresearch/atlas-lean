/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Real

/-!
# Equicontinuous sequences converging on a dense set

Let `F n : X → E` be an equicontinuous sequence of maps from a pseudometric space into a complete
metric space. If `F n a` converges for every `a` in a dense set `A`, then `F n x` converges for
every `x`, and the limit is continuous and agrees with the given limits on `A`.

Each `(F n x)` is Cauchy by equicontinuity and density; the limit inherits the uniform modulus of
continuity.

## Main results

* `Equicontinuous.exists_continuous_tendsto_of_dense`
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace Equicontinuous

/-- An equicontinuous sequence `F n : X → E` into a complete metric space that converges pointwise
to `g` on a dense set `A` converges pointwise on all of `X` to a continuous `φ` extending `g`. -/
theorem exists_continuous_tendsto_of_dense
    {X E : Type*} [PseudoMetricSpace X] [MetricSpace E] [CompleteSpace E]
    (A : Set X) (hA : Dense A)
    (F : ℕ → X → E) (g : A → E)
    (hF : Equicontinuous F)
    (hconv : ∀ a : A, Tendsto (fun n => F n a) atTop (𝓝 (g a))) :
    ∃ φ : X → E,
      Continuous φ ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (φ x))) ∧
      (∀ a : A, φ a = g a) := by
  replace hF : ∀ x : X, ∀ ε : ℝ, ε > 0 →
      ∃ δ : ℝ, δ > 0 ∧ ∀ n y, δ > dist y x → ε > dist (F n y) (F n x) := fun x ε hε => by
    obtain ⟨δ, hδ, h⟩ := Metric.equicontinuousAt_iff.mp (hF x) ε hε
    exact ⟨δ, hδ, fun n y hy => by rw [dist_comm]; exact h y hy n⟩
  have hcauchy : ∀ x, CauchySeq (fun n => F n x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := hF x (ε / 4) (by positivity)
    obtain ⟨a, ha, hxa⟩ := hA.exists_dist_lt x hδ
    have ha_cauchy : CauchySeq (fun n => F n a) := (hconv ⟨a, ha⟩).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha_cauchy (ε / 4) (by positivity)
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hma : ε / 4 > dist (F m x) (F m a) := by
      rw [dist_comm]
      exact hclose m a (by simpa [dist_comm] using hxa)
    have hna : ε / 4 > dist (F n a) (F n x) :=
      hclose n a (by simpa [dist_comm] using hxa)
    apply lt_of_le_of_lt
    · calc
        dist (F m x) (F n x) ≤
            dist (F m x) (F m a) + dist (F m a) (F n x) := dist_triangle _ _ _
        _ ≤ dist (F m x) (F m a) +
            (dist (F m a) (F n a) + dist (F n a) (F n x)) := by
              gcongr
              exact dist_triangle _ _ _
        _ = dist (F m x) (F m a) + dist (F m a) (F n a) +
            dist (F n a) (F n x) := by ring
    · have hmn := hN m hm n hn
      linarith
  choose φ hφ using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, ?_, hφ, ?_⟩
  · rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hclose⟩ := hF x (ε / 2) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    have hdist : Tendsto (fun n => dist (F n y) (F n x)) atTop
        (𝓝 (dist (φ y) (φ x))) := (hφ y).dist (hφ x)
    have hle : dist (φ y) (φ x) ≤ ε / 2 := by
      apply le_of_tendsto hdist
      filter_upwards with n
      exact le_of_lt (hclose n y hy)
    linarith
  · intro a
    exact tendsto_nhds_unique (hφ a) (hconv a)

end Equicontinuous

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.ContinuousMap.ArzelaAscoliSequences
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence

open MathlibExt.ArzelaAscoliSequences Filter Set Topology

-- The bound on this countable domain depends on the point and is unbounded in it.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → ℝ,
    ∀ x : ℕ, Tendsto (fun k => (-1 : ℝ) ^ φ k * x) atTop (𝓝 (g x)) := by
  apply exists_subseq_tendsto_of_countable (fun n (x : ℕ) => (-1 : ℝ) ^ n * x)
  intro x
  exact ⟨x, fun n => by simp [Real.norm_eq_abs]⟩

-- An unchanging sequence of coordinate functions on the closed unit interval.
example : UniformEquicontinuous (fun (_ : ℕ) (x : Icc (0 : ℝ) 1) => (x : ℝ)) := by
  apply uniformEquicontinuous_of_tendstoUniformly _ (fun _ => continuous_subtype_val) Subtype.val
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  exact Eventually.of_forall fun _ _ => by simpa using hε

private def alternating (n : ℕ) (_ : Unit) : ℝ := (-1) ^ n

private theorem alternating_bounded (x : Unit) : ∃ M : ℝ, ∀ n, ‖alternating n x‖ ≤ M :=
  ⟨1, fun n => by simp [alternating]⟩

private theorem alternating_equicont : UniformEquicontinuous alternating := by
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ⟨1, zero_lt_one, fun x y _ i => ?_⟩
  simpa [alternating] using hε

example : ∃ M : ℝ, ∀ n (x : Unit), ‖alternating n x‖ ≤ M :=
  exists_norm_le_of_uniformEquicontinuous alternating alternating_bounded alternating_equicont

-- No convergence of the original alternating sequence is assumed.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Unit → ℝ,
    TendstoUniformly (fun k => alternating (φ k)) g atTop :=
  (arzela_ascoli_seq alternating alternating_bounded alternating_equicont).2

-- Compactness of the empty family requires no function to index the estimates.
example : IsCompact (∅ : Set C(Unit, ℝ)) := by
  apply isCompact_of_isClosed_of_isBounded_of_uniformEquicontinuous _ isClosed_empty
    Bornology.isBounded_empty
  exact Metric.uniformEquicontinuous_iff.mpr fun ε _ =>
    ⟨1, zero_lt_one, fun _ _ _ i => i.property.elim⟩

-- The derivative-bound conclusion also works on a degenerate interval at its endpoint.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ,
    TendstoUniformlyOn (fun k (x : ℝ) => x + (-1 : ℝ) ^ φ k) g atTop (Icc 0 0) := by
  refine exists_subseq_tendstoUniformlyOn_of_hasDerivWithinAt
    (fun n (x : ℝ) => x + (-1 : ℝ) ^ n) (fun _ _ => 1) ?_ ?_ 0 (by simp) ?_
  · intro n x _
    exact ((hasDerivAt_id x).add_const ((-1 : ℝ) ^ n)).hasDerivWithinAt
  · exact ⟨1, fun _ _ _ => by simp⟩
  · exact ⟨1, fun n => by simp⟩

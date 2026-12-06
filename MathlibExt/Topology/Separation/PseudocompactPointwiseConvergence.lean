/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Pointwise convergence on pseudocompact sets extends to a zero set

Let `E` be a pseudocompact subset of a topological space `X` (every continuous real function on `E`
is bounded) and let `fₙ : X → ℝ` be continuous functions converging pointwise on `E`. Then they
converge pointwise on a zero set `F = u ⁻¹' {0}` of a continuous function `u` containing `E`.

The map `x ↦ (fₙ x)ₙ` into `ℕ → ℝ` sends `E` onto a closed set (pseudocompactness rules out limit
points outside the image), and `F` is the preimage of this set, the zero set of the distance to it.

## Main results

* `exists_zero_set_superset_tendsto_of_pseudocompact`: the zero set exists.
-/

@[expose] public section

open scoped PiCountable

/-- If every continuous real function on `E` is bounded and the continuous functions `f n` converge
pointwise on `E`, then they converge pointwise on some zero set `u ⁻¹' {0}` of a continuous
`u : X → ℝ` containing `E`. -/
theorem exists_zero_set_superset_tendsto_of_pseudocompact {X : Type*} [TopologicalSpace X]
    (E : Set X) (hE_pseudocompact : ∀ φ : E → ℝ, Continuous φ → ∃ M : ℝ, ∀ x : E, |φ x| ≤ M)
    (f : ℕ → X → ℝ) (hf_cont : ∀ n, Continuous (f n))
    (hconv : ∀ x ∈ E, ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds l)) :
    ∃ F : Set X, E ⊆ F ∧ (∃ u : X → ℝ, Continuous u ∧ F = u ⁻¹' ({0} : Set ℝ)) ∧
      ∀ x ∈ F, ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (nhds l) := by
  by_cases hE : E.Nonempty
  · let diagMap : X → (ℕ → ℝ) := fun x n => f n x
    have hdiag_cont : Continuous diagMap := continuous_pi (fun n => hf_cont n)
    have dist_pos_of_ne : ∀ (a b : ℕ → ℝ), a ≠ b → 0 < dist a b := by
      intro a b hab
      have : ¬ Inseparable a b := fun hi => hab hi.eq
      rw [Metric.inseparable_iff] at this
      exact lt_of_le_of_ne dist_nonneg (Ne.symm this)
    have hclosed : IsClosed (diagMap '' E) := by
      rw [isClosed_iff_clusterPt]
      intro y hy
      by_contra h_not_mem
      have h_ne : ∀ x ∈ E, diagMap x ≠ y := by
        intro x hx heq
        exact h_not_mem ⟨x, hx, heq⟩
      have h_dist_pos : ∀ x ∈ E, 0 < dist (diagMap x) y := by
        intro x hx
        exact dist_pos_of_ne _ _ (h_ne x hx)
      let φ : E → ℝ := fun x => (dist (diagMap x.val) y)⁻¹
      have hφ_cont : Continuous φ := by
        apply Continuous.inv₀
        · exact (hdiag_cont.comp continuous_subtype_val).dist continuous_const
        · intro ⟨x, hx⟩
          exact ne_of_gt (h_dist_pos x hx)
      obtain ⟨M, hM⟩ := hE_pseudocompact φ hφ_cont
      have hMpos : 0 < |M| + 1 := by linarith [abs_nonneg M]
      have h_eps : (|M| + 1)⁻¹ > (0 : ℝ) := inv_pos.mpr hMpos
      obtain ⟨z, ⟨x₀, hx₀, rfl⟩, hz_dist⟩ := Metric.mem_closure_iff.mp
        (mem_closure_iff_clusterPt.mpr hy) _ h_eps
      have h4 : φ ⟨x₀, hx₀⟩ > 0 := inv_pos.mpr (h_dist_pos x₀ hx₀)
      have h5 : φ ⟨x₀, hx₀⟩ ≤ M := by
        have := hM ⟨x₀, hx₀⟩
        linarith [abs_of_pos h4]
      have h9 : (|M| + 1)⁻¹ ≤ dist (diagMap x₀) y := by
        have : (|M| + 1)⁻¹ ≤ (φ ⟨x₀, hx₀⟩)⁻¹ := by
          apply inv_anti₀ h4
          linarith [le_abs_self M]
        simp only [φ, inv_inv] at this
        exact this
      rw [dist_comm] at hz_dist
      linarith
    have hne : (diagMap '' E).Nonempty := hE.image diagMap
    let u : X → ℝ := fun x => Metric.infDist (diagMap x) (diagMap '' E)
    have hu_cont : Continuous u := (Metric.continuous_infDist_pt _).comp hdiag_cont
    let F := u ⁻¹' ({0} : Set ℝ)
    refine ⟨F, ?_, ⟨u, hu_cont, rfl⟩, ?_⟩
    · intro x hx
      change u x = 0
      exact Metric.infDist_zero_of_mem (Set.mem_image_of_mem diagMap hx)
    · intro x hx
      have hx' : u x = 0 := hx
      have h_mem : diagMap x ∈ diagMap '' E :=
        (hclosed.mem_iff_infDist_zero hne).mpr hx'
      obtain ⟨x₁, hx₁, heq⟩ := h_mem
      have h_fn_eq : ∀ n, f n x = f n x₁ := fun n => (congr_fun heq n).symm
      obtain ⟨l, hl⟩ := hconv x₁ hx₁
      exact ⟨l, by convert hl using 1; ext n; exact h_fn_eq n⟩
  · have hE' : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    subst hE'
    exact ⟨∅, Set.empty_subset _, ⟨fun _ => 1, continuous_const, by simp⟩,
      fun x hx => hx.elim⟩

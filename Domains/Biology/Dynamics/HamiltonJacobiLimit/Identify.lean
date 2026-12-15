/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ApproxLimit

/-!
# Identification of limits as viscosity solutions

Draft. Uniform limits on closed balls of compensator surfaces satisfying `ApproxLimit.Hyp` are
viscosity solutions of the Hamilton–Jacobi equation on the open time strip.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Metric MeasureTheory Interpolation
open MathlibExt.Analysis.ViscositySolution

namespace Identify

variable {m : ℕ+}

theorem continuous_surf (A : Fin (m : ℕ) → ℝ → ℝ) (hA : ∀ i, Continuous (A i)) :
    Continuous (ApproxStep.surf m A) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hl : Continuous (lift (fun i => A i t₀)) := continuous_lift _
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1 (hl.continuousAt (x := y₀)) (ε / 2)
    (by positivity)
  have hfin : ∀ᶠ t in 𝓝 t₀, ∀ i, |A i t - A i t₀| < ε / 2 := by
    rw [Filter.eventually_all]
    intro i
    have := Metric.continuousAt_iff.1 ((hA i).continuousAt (x := t₀)) (ε / 2) (by positivity)
    obtain ⟨δ, hδ, h⟩ := this
    exact Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => by
      have := h ht; rwa [Real.dist_eq] at this⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 hfin
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {z} hz => ?_⟩
  obtain ⟨t, y⟩ := z
  rw [Prod.dist_eq] at hz
  have ht : dist t t₀ < δ₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hz (min_le_left _ _))
  have hy : dist y y₀ < δ₂ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hz (min_le_right _ _))
  have e1 : |ApproxStep.surf m A (t, y) - ApproxStep.surf m A (t₀, y)| ≤ ε / 2 := by
    unfold ApproxStep.surf
    exact abs_interpolate_sub_le _ _ (fun i => (h₁ ht i).le) _
  have e2 : |ApproxStep.surf m A (t₀, y) - ApproxStep.surf m A (t₀, y₀)| < ε / 2 := by
    unfold ApproxStep.surf
    simp only
    rw [interpolate_coe, interpolate_coe]
    have := h₂ hy; rwa [Real.dist_eq] at this
  rw [Real.dist_eq]
  calc |ApproxStep.surf m A (t, y) - ApproxStep.surf m A (t₀, y₀)|
      ≤ |ApproxStep.surf m A (t, y) - ApproxStep.surf m A (t₀, y)| +
        |ApproxStep.surf m A (t₀, y) - ApproxStep.surf m A (t₀, y₀)| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- **Identification.** -/
theorem isViscositySolution_of_hyp {T : ℝ} {b d p : Trait → ℝ} {G : ℝ → ℝ}
    {bbar dbar pbar Lp Lbd L' R₀ Dg CRb : ℝ}
    {K : ℕ → ℕ} {m : ℕ → ℕ+} {A : ∀ j, Fin (m j) → ℝ → ℝ} {Y : ∀ j, ℝ → Population (m j)}
    {θ N₀ CR : ℕ → ℝ}
    (H : ApproxLimit.Hyp T b d p G bbar dbar pbar Lp Lbd L' R₀ Dg CRb K m A Y θ N₀ CR)
    (hmom : ∀ a : ℝ, 0 ≤ a → Integrable fun h => G h * Real.exp (a * |h|))
    (hA : ∀ j i, Continuous (A j i)) {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u {z : ℝ × ℝ | z.1 ∈ Ioo 0 T})
    (hconv : ∀ z r, closedBall z r ⊆ {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} → ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ y ∈ closedBall z r, |ApproxStep.surf (m j) (A j) y - u y| < ε) :
    IsViscositySolution (hamiltonian b d p G) {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} u := by
  have hΩ : IsOpen {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} := isOpen_Ioo.preimage continuous_fst
  have hUc : ∀ j, ContinuousOn (ApproxStep.surf (m j) (A j)) {z : ℝ × ℝ | z.1 ∈ Ioo 0 T} :=
    fun j => (continuous_surf (A j) (hA j)).continuousOn
  set Hr : ℝ × ℝ → ℝ → ℝ := fun z q =>
    b (z.2 : Trait) - d (z.2 : Trait) + p (z.2 : Trait) * ∫ h, G h * Real.exp (h * q)
  have hF : hamiltonian b d p G = fun z _ D => D (1, 0) - Hr z (D (0, 1)) := rfl
  rw [hF]
  exact ⟨Stability.sub_of_approx hΩ hu _ hUc hconv Hr
      (fun ψ hψ z r hr hball zs hzs hev => ApproxLimit.approx_sub H hmom hψ hr hball hzs hev),
    Stability.super_of_approx hΩ hu _ hUc hconv Hr
      (fun ψ hψ z r hr hball zs hzs hev => ApproxLimit.approx_super H hmom hψ hr hball hzs hev)⟩

end Identify

end WantedExt.Biology.HamiltonJacobiLimitWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Subgradients at constrained minimizers

The separating-hyperplane argument is adapted from the formalization of Srebro, Sridharan and
Tewari, *On the Universality of Online Mirror Descent* (2011).
-/

/-- If a continuous convex function minus a continuous linear functional `p` is minimized at
`w` on a convex set, then the function has a global subgradient `g` at `w` such that
`p - g` is nonpositive on every feasible displacement from `w`. -/
public theorem ConvexOn.exists_subgradient_of_isMinOn_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {Ψ : E → ℝ} (hconvex : ConvexOn ℝ Set.univ Ψ)
    (hcont : Continuous Ψ) (hW : Convex ℝ s) (p : E →L[ℝ] ℝ) {w : E} (hw : w ∈ s)
    (hmin : IsMinOn (fun v ↦ Ψ v - p v) s w) :
    ∃ g : E →L[ℝ] ℝ, (∀ v, Ψ w + g (v - w) ≤ Ψ v) ∧
      ∀ v ∈ s, (p - g) (v - w) ≤ 0 := by
  let m := Ψ w - p w
  let U : Set (E × ℝ) := {z | Ψ z.1 < z.2}
  let T : Set (E × ℝ) := {z | z.1 ∈ s ∧ z.2 ≤ m + p z.1}
  have hUc : Convex ℝ U := by
    simpa [U] using hconvex.convex_strict_epigraph
  have hUo : IsOpen U := isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hTc : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨hW hx.1 hy.1 ha hb hab, ?_⟩
    change a * x.2 + b * y.2 ≤ m + p (a • x.1 + b • y.1)
    simp only [map_add, map_smul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hx.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2 hb
    have hmul : a * m + b * m = m := by nlinarith [congrArg (fun x : ℝ ↦ x * m) hab]
    nlinarith
  have hdisjoint : Disjoint U T := Set.disjoint_left.mpr (by
    intro z hz ht
    have hm : Ψ w - p w ≤ Ψ z.1 - p z.1 := hmin ht.1
    dsimp [U] at hz
    have ht' : z.2 ≤ Ψ w - p w + p z.1 := ht.2
    linarith)
  obtain ⟨F, s, hFs, hFt⟩ := geometric_hahn_banach_open hUc hUo hTc hdisjoint
  let H : E × ℝ →L[ℝ] ℝ := -F
  let c : ℝ := H (0, 1)
  let l : E →L[ℝ] ℝ := H.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hdecomp : ∀ u : E, ∀ t : ℝ, H (u, t) = l u + c * t := by
    intro u t
    have heq : (u, t) = (u, 0) + t • (0, (1 : ℝ)) := by ext <;> simp
    rw [heq, map_add, map_smul]
    simp [l, c, mul_comm]
  have hU : ∀ z ∈ U, -s < H z := fun z hz ↦ by
    change -s < -(F z)
    exact neg_lt_neg (hFs z hz)
  have hT : ∀ z ∈ T, H z ≤ -s := fun z hz ↦ by
    change -(F z) ≤ -s
    exact neg_le_neg (hFt z hz)
  have hboundary : ∀ v, -s ≤ l v + c * Ψ v := by
    intro v
    apply le_of_forall_pos_le_add
    intro ε hε
    have he : 0 < ε / (|c| + 1) := div_pos hε (by positivity)
    have h := hU (v, Ψ v + ε / (|c| + 1)) (by exact lt_add_of_pos_right _ he)
    rw [hdecomp] at h
    have haux : c * (ε / (|c| + 1)) ≤ ε := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < |c| + 1 by positivity)).mpr
      nlinarith [le_abs_self c]
    nlinarith
  have hwt : (w, Ψ w) ∈ T := ⟨hw, by dsimp [m]; linarith⟩
  have hweq : H (w, Ψ w) = -s := by
    apply le_antisymm (hT _ hwt)
    simpa [hdecomp] using hboundary w
  have hc : 0 < c := by
    have h := hU (w, Ψ w + 1) (by change Ψ w < Ψ w + 1; linarith)
    rw [← hweq, hdecomp, hdecomp] at h
    nlinarith
  let g : E →L[ℝ] ℝ := (-c⁻¹) • l
  have hgw : ∀ v, c * g (v - w) = l w - l v := by
    intro v
    simp only [g, smul_apply, smul_eq_mul, map_sub]
    field_simp
    ring
  refine ⟨g, ?_, ?_⟩
  · intro v
    have h := hboundary v
    rw [← hweq, hdecomp] at h
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_add, hgw]
    linarith
  · intro v hv
    have h := hT (v, m + p v) ⟨hv, le_rfl⟩
    rw [← hweq, hdecomp, hdecomp] at h
    have hcalc : c * ((p - g) (v - w)) =
        c * p v - c * p w - l w + l v := by
      simp only [sub_apply, mul_sub, map_sub]
      have hg' := hgw v
      rw [map_sub] at hg'
      nlinarith
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_zero, hcalc]
    dsimp [m] at h
    nlinarith

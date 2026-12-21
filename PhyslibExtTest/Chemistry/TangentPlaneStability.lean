/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.TangentPlaneStability
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the tangent-plane stability criterion

Concrete two-component checks of `WantedExt.Chemistry.tangent_plane_stability` on a
non-degenerate interior feed with a linear molar Gibbs energy model. The linear model gives
equality in both directions, so each direction of the equivalence is exercised on the same
nontrivial feed with strictly positive, non-uniform amounts.

A second, non-convex model `w ↦ -((w 0) * (w 0))` has negative tangent-plane distance at
the interior trial composition `![1 / 2, 1 / 2]`, so the supporting-gradient side fails;
the contrapositive of the reverse direction then yields a material-balanced split whose
energy is below `g z`.
-/

public section

open Chemistry.Amounts MathlibExt.SupportingGradient PhyslibExt.Chemistry WantedExt.Chemistry

namespace PhyslibExtTest.Chemistry.TangentPlaneStability

private theorem hn_two : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := by
  rw [Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> norm_num

private theorem hdiff_linear :
    HasFDerivWithinAt ⇑((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
      ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
      {w : Fin 2 → ℝ | ∑ i, w i = 1} (moleFraction (![1, 2] : Fin 2 → ℝ)) := by
  exact ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt.hasFDerivWithinAt

private theorem hsupp_linear :
    IsSupportingGradient ⇑((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
      {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (moleFraction (![1, 2] : Fin 2 → ℝ))
      ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) := by
  intro y _
  rw [map_sub, add_sub_cancel]

private theorem hsplit_linear :
    ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → Fin 2 → ℝ),
      (∀ j, 0 ≤ lam j) →
      (∀ j, w j ∈ {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) →
      (∑ j, lam j = 1) → (∑ j, lam j • w j = moleFraction (![1, 2] : Fin 2 → ℝ)) →
      ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) (moleFraction (![1, 2] : Fin 2 → ℝ)) ≤
        ∑ j, lam j * ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) (w j) := by
  intro m lam w _ _ _ hbal
  have h : ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) (∑ j, lam j • w j) =
      ∑ j, lam j * ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) (w j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul]
  rw [hbal] at h
  rw [← h]

private theorem forward_uses_mp :
    ∀ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → Fin 2 → ℝ),
      (∀ j, 0 ≤ lam j) →
      (∀ j, w j ∈ {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) →
      (∑ j, lam j = 1) → (∑ j, lam j • w j = moleFraction (![1, 2] : Fin 2 → ℝ)) →
      ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) (moleFraction (![1, 2] : Fin 2 → ℝ)) ≤
        ∑ j, lam j * ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) (w j) :=
  (tangent_plane_stability ⇑((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
    (![1, 2] : Fin 2 → ℝ) hn_two ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
    hdiff_linear).mp hsupp_linear

private theorem reverse_uses_mpr :
    IsSupportingGradient ⇑((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
      {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (moleFraction (![1, 2] : Fin 2 → ℝ))
      ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ) :=
  (tangent_plane_stability ⇑((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
    (![1, 2] : Fin 2 → ℝ) hn_two ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)
    hdiff_linear).mpr hsplit_linear

private theorem hz0_eq : (moleFraction (![1, 2] : Fin 2 → ℝ)) 0 = 1 / 3 := by
  unfold moleFraction
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

private theorem hdiff_quad :
    HasFDerivWithinAt (fun w : Fin 2 → ℝ => -((w 0) * (w 0)))
      ((-(2 * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0)) •
        ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ))
      {w : Fin 2 → ℝ | ∑ i, w i = 1} (moleFraction (![1, 2] : Fin 2 → ℝ)) := by
  have hmul : HasDerivAt (fun y : ℝ => y * y)
      (2 * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0)
      ((moleFraction (![1, 2] : Fin 2 → ℝ)) 0) := by
    have h := (hasDerivAt_id' ((moleFraction (![1, 2] : Fin 2 → ℝ)) 0)).fun_mul
      (hasDerivAt_id' ((moleFraction (![1, 2] : Fin 2 → ℝ)) 0))
    have h2 : (1 : ℝ) * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0 +
        (moleFraction (![1, 2] : Fin 2 → ℝ)) 0 * 1 =
        2 * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0 := by ring
    rw [h2] at h
    exact h
  have hneg : HasDerivAt (fun y : ℝ => -(y * y))
      (-(2 * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0))
      ((moleFraction (![1, 2] : Fin 2 → ℝ)) 0) := hmul.neg
  exact (hneg.comp_hasFDerivAt (moleFraction (![1, 2] : Fin 2 → ℝ))
    ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ).hasFDerivAt).hasFDerivWithinAt

private theorem hw_quad_mem :
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈
      {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  constructor
  · rw [Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> norm_num
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

private theorem hneg_quad :
    ¬ IsSupportingGradient (fun w : Fin 2 → ℝ => -((w 0) * (w 0)))
      {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
      (moleFraction (![1, 2] : Fin 2 → ℝ))
      ((-(2 * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0)) •
        ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ)) := by
  intro hsupp
  have hle := hsupp _ hw_quad_mem
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.cons_val_zero] at hle
  rw [hz0_eq] at hle
  norm_num at hle

private theorem quad_lowering_split :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (w : Fin m → Fin 2 → ℝ),
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, w j ∈ {w : Fin 2 → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}) ∧
      (∑ j, lam j = 1) ∧ (∑ j, lam j • w j = moleFraction (![1, 2] : Fin 2 → ℝ)) ∧
      ∑ j, lam j * (fun w : Fin 2 → ℝ => -((w 0) * (w 0))) (w j) <
        (fun w : Fin 2 → ℝ => -((w 0) * (w 0))) (moleFraction (![1, 2] : Fin 2 → ℝ)) := by
  by_contra hcon
  push Not at hcon
  exact hneg_quad ((tangent_plane_stability (fun w : Fin 2 → ℝ => -((w 0) * (w 0)))
    (![1, 2] : Fin 2 → ℝ) hn_two
    ((-(2 * (moleFraction (![1, 2] : Fin 2 → ℝ)) 0)) •
      ((ContinuousLinearMap.proj (0 : Fin 2)) : (Fin 2 → ℝ) →L[ℝ] ℝ))
    hdiff_quad).mpr hcon)

end PhyslibExtTest.Chemistry.TangentPlaneStability

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.TangentPlaneStability

/-!
# Tests for the tangent-plane stability criterion

Concrete two-component checks of `PhyslibExt.Chemistry.tangent_plane_stability` on a
non-degenerate interior feed with a linear molar Gibbs energy model. The linear model gives
equality in both directions, so each direction of the equivalence is exercised on the same
nontrivial feed with strictly positive, non-uniform amounts.
-/

public section

open Chemistry.Amounts MathlibExt.SupportingGradient PhyslibExt.Chemistry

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

end PhyslibExtTest.Chemistry.TangentPlaneStability

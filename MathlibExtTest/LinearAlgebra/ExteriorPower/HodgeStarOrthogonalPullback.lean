/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorPower.HodgeStarOrthogonalPullback

/-! Tests of the determinant sign and the base point in two dimensions of opposite parity. -/

open Module exteriorPower MathlibExt.LinearAlgebra.HodgeStarEuclidean
open scoped ContDiff

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def J (n j : ℕ) : ⋀[ℝ]^j (V n) ≃ₗ[ℝ] (V n [⋀^Fin j]→ₗ[ℝ] ℝ) :=
  (LinearEquiv.ofBijective (innerₗ _) bijective_innerₗ).trans alternatingMapLinearEquiv.symm

private noncomputable def S {n k : ℕ} (hk : k ≤ n) :=
  (J n k).symm.trans ((hodgeStar (innerₗ (V n)) bijective_innerₗ
    (volumeEquivOfBasis (EuclideanSpace.basisFun (Fin n) ℝ))
    (show k + (n - k) = finrank ℝ (V n) by simp [V, Nat.add_sub_of_le hk])).trans (J n (n - k)))

private theorem det_negation (n : ℕ) :
    (LinearIsometryEquiv.neg ℝ (E := V n)).toLinearMap.det = (-1 : ℝ) ^ n := by
  have h : (LinearIsometryEquiv.neg ℝ (E := V n)).toLinearMap =
      (-1 : ℝ) • (LinearMap.id : Module.End ℝ (V n)) := by
    apply LinearMap.ext fun v => ?_
    change -v = (-1 : ℝ) • v
    simp
  rw [h, LinearMap.det_smul]
  simp [V]

-- Reflection of the line reverses orientation. The value of the 0-form is taken at -x.
example (α : {f : V 1 → V 1 [⋀^Fin 0]→L[ℝ] ℝ // ContDiff ℝ ∞ f}) (x : V 1) :
    ((S (n := 1) (k := 0) (by decide)) (α.val (-x)).toAlternatingMap).compLinearMap
        (-LinearMap.id) =
      -((S (n := 1) (k := 0) (by decide)) ((α.val (-x)).toAlternatingMap.compLinearMap
        (-LinearMap.id))) := by
  let A : V 1 ≃ₗᵢ[ℝ] V 1 := LinearIsometryEquiv.neg ℝ
  have h := hodgeStar_orthogonal_pullback (n := 1) (k := 0) (by decide) A α x
  have hd : A.toLinearMap.det = -1 := by simpa using det_negation 1
  rw [hd] at h
  exact h.trans (neg_one_smul ℝ ((S (n := 1) (k := 0) (by decide))
    ((α.val (-x)).toAlternatingMap.compLinearMap (-LinearMap.id))))

-- The half-turn of the plane preserves orientation, so there is no minus sign for 1-forms.
example (α : {f : V 2 → V 2 [⋀^Fin 1]→L[ℝ] ℝ // ContDiff ℝ ∞ f}) (x : V 2) :
    ((S (n := 2) (k := 1) (by decide)) (α.val (-x)).toAlternatingMap).compLinearMap
        (-LinearMap.id) =
      (S (n := 2) (k := 1) (by decide)) ((α.val (-x)).toAlternatingMap.compLinearMap
        (-LinearMap.id)) := by
  let A : V 2 ≃ₗᵢ[ℝ] V 2 := LinearIsometryEquiv.neg ℝ
  have h := hodgeStar_orthogonal_pullback (n := 2) (k := 1) (by decide) A α x
  have hd : A.toLinearMap.det = 1 := by simpa using det_negation 2
  rw [hd] at h
  exact h.trans (one_smul ℝ _)

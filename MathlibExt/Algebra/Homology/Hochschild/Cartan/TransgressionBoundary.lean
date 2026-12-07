/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CyclicDerivatives

/-!
# The cyclic transgression boundary identity

The first-order cyclic faces have the native Hochschild boundary on
their diagonal and minus contraction in their lower-left component.
The omitted-last-face boundary has zero lower-left component.
Extracting the actual norm-transfer equation proves
F_(n+1)b′_(n+1)-b_(n+1)F_n=-e_(n+1)N_n.

The identity is earned by the native faces and D's Leibniz rule,
not by an assumed Cartan homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.LinearAlgebra

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.TransgressionBoundary

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
local notation "W" => NonUnital.chainLevel k A A

/-- The existing full boundary has the same ground-ring signed face sum. -/
theorem boundary_faces (n : ℕ) :
    ((NonUnital.bComplex k A).d (n + 1) n).hom =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val • TangentFaces.face k A n i := by
  have h := congrArg ModuleCat.Hom.hom (NonUnital.bComplex_d k A n)
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_smul,
    ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-- The native b-prime boundary omits exactly the last face. -/
theorem boundaryPrime_faces (n : ℕ) :
    ((NonUnital.bPrimeComplex k A).d (n + 1) n).hom =
      ∑ i : Fin (n + 1), (-1 : k) ^ i.val • TangentFaces.face k A n i.castSucc := by
  have h := congrArg ModuleCat.Hom.hom (NonUnital.bPrimeComplex_d k A n)
  simpa only [ModuleCat.hom_sum, ModuleCat.hom_smul,
    ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

private theorem sign_square (n : ℕ) : (-1 : k) ^ n * (-1 : k) ^ n = 1 := by
  rw [← pow_add, show n + n = 2 * n by omega, pow_mul]
  simp

/-- The actual weighted first-order boundary component is minus the original contraction. -/
theorem boundaryCoefficient (D : Derivation k A A) (n : ℕ) :
    (∑ i : Fin (n + 2), (-1 : k) ^ i.val • TangentFaces.faceDot k A D n i) =
      -(contraction k A D n).hom := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, TangentFaces.faceDot_castSucc, smul_zero, Finset.sum_const_zero,
    zero_add, TangentFaces.faceDot, dif_pos rfl, Fin.val_last, TangentFaces.lastDot,
    smul_smul, sign_square, one_smul]
  simp only [contraction, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
    TangentFaces.cycleDot, neg_neg]
  rfl

/-- The first-order omitted boundary is the native b-prime map with zero correction. -/
theorem lifted_boundaryPrime (D : Derivation k A A) (n : ℕ) :
    (∑ i : Fin (n + 1), (-1 : k) ^ i.val • TangentFaces.liftedFace k A D n i.castSucc) =
      FirstOrder.lift ((NonUnital.bPrimeComplex k A).d (n + 1) n).hom 0 := by
  simp only [TangentFaces.liftedFace, ← FirstOrder.lift_smul]
  rw [← FirstOrder.lift_sum]
  rw [← boundaryPrime_faces]
  simp only [TangentFaces.faceDot_castSucc, smul_zero, Finset.sum_const_zero]

/-- The actual first-order full boundary retains its native diagonal and minus contraction. -/
theorem lifted_boundary (D : Derivation k A A) (n : ℕ) :
    (∑ i : Fin (n + 2), (-1 : k) ^ i.val • TangentFaces.liftedFace k A D n i) =
      FirstOrder.lift ((NonUnital.bComplex k A).d (n + 1) n).hom
        (-(contraction k A D n).hom) := by
  simp only [TangentFaces.liftedFace, ← FirstOrder.lift_smul]
  rw [← FirstOrder.lift_sum, ← boundary_faces, boundaryCoefficient]

/-- The actual first-order finite norm has the native diagonal norm and the computed transgression. -/
theorem lifted_norm (D : Derivation k A A) (n : ℕ) :
    (∑ j : Fin (n + 1), TangentFaces.liftedCycle k A D n ^ j.val) =
      FirstOrder.lift (NonUnital.normMap k A n).hom (transgression k A D n).hom := by
  rw [Fin.sum_univ_eq_sum_range]
  change (∑ j ∈ Finset.range (n + 1),
    FirstOrder.lift (TangentFaces.cycle k A n) (TangentFaces.cycleDot k A D n) ^ j) = _
  rw [FirstOrder.lift_norm]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    ← CyclicDerivatives.norm_fin, CyclicDerivatives.normCoefficient_transgression]

/-- The transgression boundary equation is the lower-left component of the earned finite norm transfer. -/
theorem identity (D : Derivation k A A) (n : ℕ) :
    transgression k A D (n + 1) ≫ (NonUnital.bPrimeComplex k A).d (n + 1) n -
      (NonUnital.bComplex k A).d (n + 1) n ≫ transgression k A D n =
        -(contraction k A D n ≫ NonUnital.normMap k A n) := by
  have h := TangentFaces.lifted_norm_transfer k A D n
  rw [lifted_boundaryPrime, lifted_norm, lifted_norm, lifted_boundary,
    FirstOrder.lift_comp, FirstOrder.lift_comp] at h
  have hc := FirstOrder.coefficient_eq_of_lift_eq h
  simp only [LinearMap.zero_comp, zero_add, LinearMap.comp_neg] at hc
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_neg]
  rw [hc]
  abel

end ModuleCat.Algebra.Hochschild.Cartan.TransgressionBoundary

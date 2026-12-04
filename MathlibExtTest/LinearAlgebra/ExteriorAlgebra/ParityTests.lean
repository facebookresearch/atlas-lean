/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
import MathlibExt.RingTheory.SuperAlgebra.GradedTensor
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Exterior coordinates and Koszul tensors over general scalars, with actual
real and complex two-generator clients. The nonzero mixed product detects the
sign, and tensor multiplication is not replaced by ordinary commutative multiplication. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.ExteriorParity

variable (R : Type*) [CommRing R]

abbrev V := Fin 2 → R
abbrev E := ExteriorAlgebra R (V R)

def theta (i : Fin 2) : E R := (Pi.basisFun R (Fin 2)).ExteriorAlgebra {i}

def superData : SuperCommAlgebra R (E R) := ExteriorAlgebra.paritySuperCommAlgebra

variable [Invertible (2 : R)]

lemma cancel_two (x : E R) (hx : (2 : R) • x = 0) : x = 0 := by
  have h := congrArg (fun y : E R ↦ (⅟ (2 : R)) • y) hx
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h

local notation "p" => SuperCommAlgebra.parity (superData R)
local notation "T" => GradedTensorProduct R (AlgHom.parityPiece p) (AlgHom.parityPiece p)
local notation "P" => GradedTensorProduct.parity p p

local instance : GradedAlgebra (P).parityPiece :=
  (P).parityPieceGrading (GradedTensorProduct.parity_involutive p p
    (superData R).involutive (superData R).involutive)

omit [Invertible (2 : R)] in
lemma theta_odd (i : Fin 2) : p (theta R i) = -theta R i := by
  change CliffordAlgebra.involute ((Pi.basisFun R (Fin 2)).ExteriorAlgebra {i}) =
    -((Pi.basisFun R (Fin 2)).ExteriorAlgebra {i})
  simpa only [Finset.card_singleton, pow_one, Units.neg_smul, one_smul] using
    ExteriorAlgebra.involute_basis (Pi.basisFun R (Fin 2)) {i}

omit [Invertible (2 : R)] in
lemma theta_ne_zero [Nontrivial R] (i : Fin 2) : theta R i ≠ 0 :=
  (Pi.basisFun R (Fin 2)).ExteriorAlgebra.ne_zero {i}

omit [Invertible (2 : R)] in
lemma theta_product_ne_zero [Nontrivial R] : theta R 0 * theta R 1 ≠ 0 := by
  let s : Set.powersetCard (Fin 2) 1 := ⟨{0}, by simp⟩
  let t : Set.powersetCard (Fin 2) 1 := ⟨{1}, by simp⟩
  have hd : Disjoint s.val t.val := by decide
  have h := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun R (Fin 2)) s t hd
  intro hz
  have hzero : (Set.powersetCard.permOfDisjoint hd).sign •
      (Pi.basisFun R (Fin 2)).ExteriorAlgebra (Set.powersetCard.disjUnion hd) = 0 :=
    h.symm.trans hz
  have hc := congrArg (fun x : E R ↦ (Set.powersetCard.permOfDisjoint hd).sign⁻¹ • x) hzero
  apply (Pi.basisFun R (Fin 2)).ExteriorAlgebra.ne_zero (Set.powersetCard.disjUnion hd)
  simpa only [smul_smul, inv_mul_cancel, one_smul, smul_zero] using hc

example : theta R 0 * theta R 1 = -(theta R 1 * theta R 0) :=
  (superData R).odd_anticomm _ _ (theta_odd R 0) (theta_odd R 1)

example : theta R 0 * theta R 0 = 0 :=
  (superData R).odd_sq_eq_zero (cancel_two R) (theta_odd R 0)

example : p (theta R 0 * theta R 1) = theta R 0 * theta R 1 := by
  rw [map_mul, theta_odd, theta_odd, neg_mul_neg]

lemma proj_zero_theta (i : Fin 2) : GradedAlgebra.proj (p).parityPiece 0 (theta R i) = 0 := by
  rw [(p).parity_proj_zero_formula, theta_odd, add_neg_cancel, smul_zero]

lemma proj_one_theta (i : Fin 2) :
    GradedAlgebra.proj (p).parityPiece 1 (theta R i) = theta R i := by
  rw [(p).parity_proj_one_formula, theta_odd, sub_neg_eq_add, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

lemma proj_zero_one : GradedAlgebra.proj (p).parityPiece 0 (1 : E R) = 1 := by
  rw [(p).parity_proj_zero_formula, map_one, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

lemma proj_one_one : GradedAlgebra.proj (p).parityPiece 1 (1 : E R) = 0 := by
  rw [(p).parity_proj_one_formula, map_one, sub_self, smul_zero]

example : CliffordAlgebra.evenOdd (0 : QuadraticForm R (V R)) 1 = (p).parityPiece 1 :=
  CliffordAlgebra.evenOdd_eq_parityPiece _ (cancel_two R) 1

omit [Invertible (2 : R)] in
example (n : ℕ) (x : Fin n → V R) :
    CliffordAlgebra.involute (ExteriorAlgebra.ιMulti R n x) =
      (-1 : ℤˣ) ^ n • ExteriorAlgebra.ιMulti R n x :=
  ExteriorAlgebra.involute_ιMulti n x

example : (GradedTensorProduct.of R (p).parityPiece (p).parityPiece).symm
    ((theta R 0) ᵍ⊗ₜ[R] (theta R 1) : T) = theta R 0 ⊗ₜ[R] theta R 1 := rfl

example : P ((theta R 0) ᵍ⊗ₜ[R] (1 : E R) : T) =
    -((theta R 0) ᵍ⊗ₜ[R] (1 : E R) : T) := by
  rw [GradedTensorProduct.parity_tmul, theta_odd, map_one]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul]

example : ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) *
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) = -(theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) := by
  let a : (p).parityPiece 1 := ⟨theta R 0, ((p).mem_parityPiece_one _).mpr (theta_odd R 0)⟩
  let b : (p).parityPiece 1 := ⟨theta R 1, ((p).mem_parityPiece_one _).mpr (theta_odd R 1)⟩
  simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul (p).parityPiece (p).parityPiece
    (1 : E R) b a (1 : E R)

example : GradedTensorProduct.parityComponent p p 0 1
    (((1 : E R) + theta R 0) ᵍ⊗ₜ[R] ((1 : E R) + theta R 1) : T) =
      ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parityComponent_tmul]
  simp only [map_add, proj_zero_one, proj_zero_theta, add_zero,
    proj_one_one, proj_one_theta, zero_add]

example : GradedTensorProduct.parityComponent p p 1 1
    (((1 : E R) + theta R 0) ᵍ⊗ₜ[R] ((1 : E R) + theta R 1) : T) =
      (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parityComponent_tmul]
  simp only [map_add, proj_one_one, proj_one_theta, zero_add]

example : P (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) =
    (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parity_tmul, theta_odd, theta_odd]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

example : GradedTensorProduct.parityLift p p (superData R)
    (GradedAlgHom.id R (p).parityPiece) (GradedAlgHom.id R (p).parityPiece)
      (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) = theta R 0 * theta R 1 :=
  GradedTensorProduct.parityLift_tmul p p (superData R) _ _ _ _

lemma tensorCancel (x : T) (hx : (2 : R) • x = 0) : x = 0 := by
  have h := congrArg (fun y : T ↦ (⅟ (2 : R)) • y) hx
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h

lemma leftOdd : P (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) =
    -(theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) := by
  rw [GradedTensorProduct.parity_tmul, theta_odd, map_one]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul]

lemma rightOdd : P ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) =
    -((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parity_tmul, theta_odd, map_one]
  simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]

example : GradedTensorProduct.parityComponent p p 1 0
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) = (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) := by
  rw [GradedTensorProduct.parityComponent_tmul, proj_one_theta, proj_zero_one]

example : P (GradedTensorProduct.parityComponent p p 1 0
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T)) =
      (-1 : ℤˣ) ^ ((1 : ZMod 2) + 0) • GradedTensorProduct.parityComponent p p 1 0
        (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) :=
  GradedTensorProduct.parity_component p p 1 0 _

example : P (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) =
    GradedTensorProduct.parityComponent p p 0 0 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) +
      GradedTensorProduct.parityComponent p p 1 1 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) -
        (GradedTensorProduct.parityComponent p p 0 1 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) +
          GradedTensorProduct.parityComponent p p 1 0 (theta R 0 ᵍ⊗ₜ[R] (1 : E R))) :=
  GradedTensorProduct.parity_eq_components p p _

example : (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) =
    GradedTensorProduct.parityComponent p p 0 0 (theta R 0 ᵍ⊗ₜ[R] theta R 1) +
      GradedTensorProduct.parityComponent p p 1 1 (theta R 0 ᵍ⊗ₜ[R] theta R 1) :=
  GradedTensorProduct.eq_even_components p p (tensorCancel R) (by
    rw [GradedTensorProduct.parity_tmul, theta_odd, theta_odd]
    simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg])

example : (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) =
    GradedTensorProduct.parityComponent p p 0 1 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) +
      GradedTensorProduct.parityComponent p p 1 0 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) :=
  GradedTensorProduct.eq_odd_components p p (tensorCancel R) (leftOdd R)

example : ((theta R 0 : E R) ᵍ⊗ₜ[R] (1 : E R) * (1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) =
    (-1 : ℤˣ) ^ (((1 : ZMod 2) + 0) * (0 + 1)) •
      ((1 : E R) ᵍ⊗ₜ[R] theta R 1 * theta R 0 ᵍ⊗ₜ[R] (1 : E R)) := by
  let a : (p).parityPiece 1 := ⟨theta R 0, ((p).mem_parityPiece_one _).mpr (theta_odd R 0)⟩
  let b : (p).parityPiece 0 := ⟨1, ((p).mem_parityPiece_zero _).mpr (map_one _)⟩
  let c : (p).parityPiece 0 := ⟨1, ((p).mem_parityPiece_zero _).mpr (map_one _)⟩
  let d : (p).parityPiece 1 := ⟨theta R 1, ((p).mem_parityPiece_one _).mpr (theta_odd R 1)⟩
  exact GradedTensorProduct.tmul_supercomm (superData R) (superData R) a b c d

example (x y : T) :
    GradedTensorProduct.parityComponent p p 1 0 x *
      GradedTensorProduct.parityComponent p p 0 1 y =
        (-1 : ℤˣ) ^ (((1 : ZMod 2) + 0) * (0 + 1)) •
          (GradedTensorProduct.parityComponent p p 0 1 y *
            GradedTensorProduct.parityComponent p p 1 0 x) :=
  GradedTensorProduct.parityComponent_supercomm (superData R) (superData R) 1 0 0 1 x y

example (x : T) : GradedTensorProduct.parityComponent p p 1 1 x * (theta R 0 ᵍ⊗ₜ[R] 1 : T) =
    (theta R 0 ᵍ⊗ₜ[R] 1 : T) * GradedTensorProduct.parityComponent p p 1 1 x :=
  GradedTensorProduct.parityComponent_central (superData R) (superData R) 1 1 (by decide) x _

example : (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) * ((1 : E R) ᵍ⊗ₜ[R] theta R 1) =
    -(((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) * (theta R 0 ᵍ⊗ₜ[R] (1 : E R))) :=
  (GradedTensorProduct.superCommAlgebra (superData R) (superData R)).odd_anticomm
    _ _ (leftOdd R) (rightOdd R)

example : GradedTensorProduct.parityIncludeLeft p p (theta R 0) =
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) := rfl

example : GradedTensorProduct.parityIncludeRight p p (theta R 1) =
    ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) := rfl

example : ((GradedTensorProduct.parityHomEquiv p p (superData R)).symm
    (GradedTensorProduct.parityLift p p (superData R)
      (GradedAlgHom.id R (p).parityPiece) (GradedAlgHom.id R (p).parityPiece))).1
        (theta R 0) = theta R 0 := by
  change theta R 0 * (1 : E R) = theta R 0
  exact mul_one _

example : ((GradedTensorProduct.parityHomEquiv p p (superData R)).symm
    (GradedTensorProduct.parityLift p p (superData R)
      (GradedAlgHom.id R (p).parityPiece) (GradedAlgHom.id R (p).parityPiece))).2
        (theta R 1) = theta R 1 := by
  change (1 : E R) * theta R 1 = theta R 1
  exact one_mul _

example (h : (P).parityPiece →ₐᵍ[R] (p).parityPiece) :
    GradedTensorProduct.parityLift p p (superData R)
      (h.comp (GradedTensorProduct.parityIncludeLeft p p))
      (h.comp (GradedTensorProduct.parityIncludeRight p p)) = h :=
  (GradedTensorProduct.parityHomEquiv p p (superData R)).apply_symm_apply h

example : ((GradedTensorProduct.parityHomEquiv p p (superData R))
    ((GradedTensorProduct.parityHomEquiv p p (superData R)).symm
      (GradedTensorProduct.parityLift p p (superData R)
        (AlgHom.toParityGradedHom p p p (fun _ ↦ rfl))
        (GradedAlgHom.id R (p).parityPiece))))
      (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) = -(theta R 0 * theta R 1) := by
  rw [(GradedTensorProduct.parityHomEquiv p p (superData R)).apply_symm_apply,
    GradedTensorProduct.parityLift_tmul]
  change p (theta R 0) * theta R 1 = -(theta R 0 * theta R 1)
  rw [theta_odd, neg_mul]

example : P (P ((theta R 0) ᵍ⊗ₜ[R] (theta R 1) : T)) =
    (theta R 0) ᵍ⊗ₜ[R] (theta R 1) :=
  GradedTensorProduct.parity_involutive p p (superData R).involutive
    (superData R).involutive _

example : GradedTensorProduct.parityComponent p p 0 0 (1 : T) +
    GradedTensorProduct.parityComponent p p 1 1 (1 : T) +
      (GradedTensorProduct.parityComponent p p 0 1 (1 : T) +
        GradedTensorProduct.parityComponent p p 1 0 (1 : T)) = 1 :=
  GradedTensorProduct.parityComponent_sum p p _

example : (GradedTensorProduct.superCommAlgebra (superData R) (superData R)).parity
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) =
      -(theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) := by
  change P (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) = _
  rw [GradedTensorProduct.parity_tmul, theta_odd, map_one]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul]

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

example : theta ℝ 0 * theta ℝ 1 ≠ 0 := theta_product_ne_zero ℝ
example : theta ℂ 0 * theta ℂ 1 ≠ 0 := theta_product_ne_zero ℂ

example : theta ℝ 0 * theta ℝ 1 = -(theta ℝ 1 * theta ℝ 0) :=
  (superData ℝ).odd_anticomm _ _ (theta_odd ℝ 0) (theta_odd ℝ 1)

example : theta ℂ 0 * theta ℂ 1 = -(theta ℂ 1 * theta ℂ 0) :=
  (superData ℂ).odd_anticomm _ _ (theta_odd ℂ 0) (theta_odd ℂ 1)

-- The nontrivial characteristic-two exterior algebra uses its native even/odd
-- grading, not a direct-sum decomposition of its coincident parity eigenspaces.
def charTwoSuper : SuperCommAlgebra (ZMod 2) (E (ZMod 2)) := ExteriorAlgebra.paritySuperCommAlgebra

example : (charTwoSuper).parity (theta (ZMod 2) 0) = -theta (ZMod 2) 0 :=
  theta_odd (ZMod 2) 0

example : theta (ZMod 2) 0 * theta (ZMod 2) 1 ≠ 0 := theta_product_ne_zero (ZMod 2)

example : theta (ZMod 2) 0 * theta (ZMod 2) 1 =
    -(theta (ZMod 2) 1 * theta (ZMod 2) 0) :=
  (charTwoSuper).odd_anticomm _ _ (theta_odd (ZMod 2) 0) (theta_odd (ZMod 2) 1)

example : ¬ (∀ x : E (ZMod 2), (2 : ZMod 2) • x = 0 → x = 0) := by
  intro h
  have hz : (1 : E (ZMod 2)) = 0 := h 1 (by
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul])
  have hscalar := congrArg ExteriorAlgebra.algebraMapInv hz
  norm_num at hscalar

end MathlibExtTest.ExteriorParity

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
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum

/-! Discriminating clients of the native Clifford/exterior gradings, including
nontrivial characteristic-two Koszul tensors. No eigenspace transport is used
for the tensor carrier, multiplication or graded universal property. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.ExteriorParity

variable (R : Type*) [CommRing R]

abbrev V := Fin 2 → R
abbrev E := ExteriorAlgebra R (V R)
abbrev G : ZMod 2 → Submodule R (E R) := CliffordAlgebra.evenOdd (0 : QuadraticForm R (V R))

def theta (i : Fin 2) : E R := (Pi.basisFun R (Fin 2)).ExteriorAlgebra {i}
def superData : SuperCommAlgebra R (E R) := ExteriorAlgebra.paritySuperCommAlgebra

local notation "T" => G R ᵍ⊗[R] G R
local notation "P" => GradedTensorProduct.parity (G R) (G R)
local notation "Cₜ" => GradedTensorProduct.parityComponent (G R) (G R)
local notation "𝒯" => GradedTensorProduct.grading (G R) (G R)

lemma signLaw : GradedAlgebra.IsSupercommutative (G R) :=
  ExteriorAlgebra.evenOdd_isSupercommutative

lemma theta_mem (i : Fin 2) : theta R i ∈ G R 1 := by
  let s : Set.powersetCard (Fin 2) 1 := ⟨{i}, Finset.card_singleton i⟩
  have hθ : theta R i = ExteriorAlgebra.ιMulti_family R 1 (Pi.basisFun R (Fin 2)) s :=
    ExteriorAlgebra.basis_apply_powersetCard (Pi.basisFun R (Fin 2)) s
  rw [hθ]
  change ExteriorAlgebra.ιMulti R 1 _ ∈ G R 1
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  exact CliffordAlgebra.ι_mem_evenOdd_one _ _

lemma theta_odd (i : Fin 2) : (superData R).parity (theta R i) = -theta R i :=
  CliffordAlgebra.involute_eq_of_mem_odd (theta_mem R i)

lemma gradeInv_theta (i : Fin 2) : GradedAlgebra.gradeInvolution (G R) (theta R i) =
    -theta R i := by
  simpa only [uzpow_one, Units.neg_smul, one_smul] using
    GradedAlgebra.gradeInvolution_of_mem (G R) (theta_mem R i)

lemma theta_ne_zero [Nontrivial R] (i : Fin 2) : theta R i ≠ 0 :=
  (Pi.basisFun R (Fin 2)).ExteriorAlgebra.ne_zero {i}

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

lemma tensor_theta_ne_zero [Nontrivial R] : (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) ≠ 0 := by
  let b := (Pi.basisFun R (Fin 2)).ExteriorAlgebra
  intro hx
  have ho := congrArg (GradedTensorProduct.of R (G R) (G R)).symm hx
  apply (b.tensorProduct b).ne_zero ({0}, {1})
  simpa only [b, Module.Basis.tensorProduct_apply, map_zero, theta,
    GradedTensorProduct.tmul, LinearEquiv.symm_apply_apply] using ho

example (s : Finset (Fin 2)) :
    CliffordAlgebra.involute ((Pi.basisFun R (Fin 2)).ExteriorAlgebra s) =
      (-1 : R) ^ s.card • (Pi.basisFun R (Fin 2)).ExteriorAlgebra s :=
  ExteriorAlgebra.involute_basis _ s

example : GradedAlgebra.gradeInvolution (G R) =
    (CliffordAlgebra.involute : E R →ₐ[R] E R) :=
  CliffordAlgebra.gradeInvolution_evenOdd _

lemma proj_zero_theta (i : Fin 2) : GradedAlgebra.proj (G R) 0 (theta R i) = 0 :=
  DirectSum.decompose_of_mem_ne (G R) (theta_mem R i) one_ne_zero

lemma proj_one_theta (i : Fin 2) : GradedAlgebra.proj (G R) 1 (theta R i) = theta R i :=
  DirectSum.decompose_of_mem_same (G R) (theta_mem R i)

lemma proj_zero_one : GradedAlgebra.proj (G R) 0 (1 : E R) = 1 :=
  DirectSum.decompose_of_mem_same (G R) (SetLike.one_mem_graded (G R))

lemma proj_one_one : GradedAlgebra.proj (G R) 1 (1 : E R) = 0 :=
  DirectSum.decompose_of_mem_ne (G R) (SetLike.one_mem_graded (G R)) zero_ne_one

example : theta R 0 * theta R 1 = -(theta R 1 * theta R 0) :=
  (superData R).odd_anticomm _ _ (theta_odd R 0) (theta_odd R 1)

lemma leftOdd : P (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) =
    -(theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) := by
  rw [GradedTensorProduct.parity_tmul, gradeInv_theta, map_one]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul]

lemma rightOdd : P ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) =
    -((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parity_tmul, gradeInv_theta, map_one]
  simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]

lemma pairEven : P (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) =
    (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parity_tmul, gradeInv_theta, gradeInv_theta]
  simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

example : ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) *
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) = -(theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) := by
  let a : G R 1 := ⟨theta R 0, theta_mem R 0⟩
  let b : G R 1 := ⟨theta R 1, theta_mem R 1⟩
  simpa using GradedTensorProduct.tmul_coe_mul_coe_tmul (G R) (G R)
    (1 : E R) b a (1 : E R)

example : Cₜ 0 1 (((1 : E R) + theta R 0) ᵍ⊗ₜ[R] ((1 : E R) + theta R 1) : T) =
    ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parityComponent_tmul]
  simp only [map_add, proj_zero_one, proj_zero_theta, add_zero,
    proj_one_one, proj_one_theta, zero_add]

example : Cₜ 1 1 (((1 : E R) + theta R 0) ᵍ⊗ₜ[R] ((1 : E R) + theta R 1) : T) =
    (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) := by
  rw [GradedTensorProduct.parityComponent_tmul]
  simp only [map_add, proj_one_one, proj_one_theta, zero_add]

example (x : T) : Cₜ 1 1 (Cₜ 1 1 x) = Cₜ 1 1 x := by
  simpa using GradedTensorProduct.parityComponent_comp (G R) (G R) 1 1 1 1 x

example (x : T) : P (Cₜ 1 0 x) = (-1 : ℤˣ) ^ ((1 : ZMod 2) + 0) • Cₜ 1 0 x :=
  GradedTensorProduct.parity_component (G R) (G R) 1 0 x

example (x : T) : Cₜ 0 0 x + Cₜ 1 1 x + (Cₜ 0 1 x + Cₜ 1 0 x) = x :=
  GradedTensorProduct.parityComponent_sum (G R) (G R) x

example (x : T) : P x = Cₜ 0 0 x + Cₜ 1 1 x - (Cₜ 0 1 x + Cₜ 1 0 x) :=
  GradedTensorProduct.parity_eq_components (G R) (G R) x

example : (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) ∈ 𝒯 1 := by
  simpa only [add_zero] using GradedTensorProduct.tmul_mem_grading (G R) (G R)
    (theta_mem R 0) (SetLike.one_mem_graded (G R))

example (i : ZMod 2) (x : T) : GradedAlgebra.proj 𝒯 i x =
    GradedTensorProduct.parityProjection (G R) (G R) i x :=
  GradedTensorProduct.proj_grading (G R) (G R) i x

example (x : T) : GradedTensorProduct.parityProjection (G R) (G R) 0 x +
    GradedTensorProduct.parityProjection (G R) (G R) 1 x = x :=
  GradedTensorProduct.parityProjection_add (G R) (G R) x

example (x : T) : GradedTensorProduct.parityProjection (G R) (G R) 0
    (GradedTensorProduct.parityProjection (G R) (G R) 1 x) = 0 := by
  simpa using GradedTensorProduct.parityProjection_comp (G R) (G R) 0 1 x

example (x y : T) : Cₜ 1 0 x * Cₜ 0 1 y ∈ 𝒯 0 :=
  GradedTensorProduct.parityComponent_mul_mem_grading (G R) (G R) 1 0 0 1 x y

example (x y : T) : GradedTensorProduct.parityProjection (G R) (G R) 1 x *
    GradedTensorProduct.parityProjection (G R) (G R) 1 y ∈ 𝒯 0 :=
  GradedTensorProduct.parityProjection_mul_mem_grading (G R) (G R) 1 1 x y

example : P = GradedAlgebra.gradeInvolution 𝒯 :=
  GradedTensorProduct.parity_eq_gradeInvolution (G R) (G R)

example (x y : T) : Cₜ 1 0 x * Cₜ 0 1 y = -(Cₜ 0 1 y * Cₜ 1 0 x) := by
  simpa using GradedTensorProduct.parityComponent_supercomm (G R) (G R)
    (signLaw R) (signLaw R) 1 0 0 1 x y

example (x y : T) : Cₜ 1 1 x * y = y * Cₜ 1 1 x :=
  GradedTensorProduct.parityComponent_central (G R) (G R)
    (signLaw R) (signLaw R) 1 1 (by decide) x y

example : (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) * ((1 : E R) ᵍ⊗ₜ[R] theta R 1) =
    -(((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) * (theta R 0 ᵍ⊗ₜ[R] (1 : E R))) :=
  (GradedTensorProduct.superCommAlgebra (G R) (G R) (signLaw R) (signLaw R)).odd_anticomm
    _ _ (leftOdd R) (rightOdd R)

def productMap : 𝒯 →ₐᵍ[R] G R := GradedTensorProduct.parityLift (G R) (G R) (G R)
  (signLaw R) (GradedAlgHom.id R (G R)) (GradedAlgHom.id R (G R))

example : productMap R (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) = theta R 0 * theta R 1 :=
  GradedTensorProduct.parityLift_tmul (G R) (G R) (G R) (signLaw R) _ _ _ _

example (x : T) : productMap R (Cₜ 1 1 x) ∈ G R 0 :=
  GradedTensorProduct.map_parityComponent_mem (G R) (G R) (G R) (productMap R).toAlgHom
    (GradedAlgHom.id R (G R)) (GradedAlgHom.id R (G R)) (fun _ _ ↦ rfl) 1 1 x

example : GradedTensorProduct.parityIncludeLeft (G R) (G R) (theta R 0) =
    (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) := rfl

example : GradedTensorProduct.parityIncludeRight (G R) (G R) (theta R 1) =
    ((1 : E R) ᵍ⊗ₜ[R] theta R 1 : T) := rfl

example : ((GradedTensorProduct.parityHomEquiv (G R) (G R) (G R) (signLaw R)).symm
    (productMap R)).1 (theta R 0) = theta R 0 := by
  change theta R 0 * (1 : E R) = theta R 0
  exact mul_one _

example : ((GradedTensorProduct.parityHomEquiv (G R) (G R) (G R) (signLaw R)).symm
    (productMap R)).2 (theta R 1) = theta R 1 := by
  change (1 : E R) * theta R 1 = theta R 1
  exact one_mul _

example (h : 𝒯 →ₐᵍ[R] G R) :
    GradedTensorProduct.parityLift (G R) (G R) (G R) (signLaw R)
      (h.comp (GradedTensorProduct.parityIncludeLeft (G R) (G R)))
      (h.comp (GradedTensorProduct.parityIncludeRight (G R) (G R))) = h :=
  (GradedTensorProduct.parityHomEquiv (G R) (G R) (G R) (signLaw R)).apply_symm_apply h

example : GradedTensorProduct.parityLift (G R) (G R) (G R) (signLaw R)
    (GradedAlgebra.gradeInvolutionHom (G R)) (GradedAlgHom.id R (G R))
      (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) = -(theta R 0 * theta R 1) := by
  rw [GradedTensorProduct.parityLift_tmul]
  change GradedAlgebra.gradeInvolution (G R) (theta R 0) * theta R 1 = _
  rw [gradeInv_theta, neg_mul]

-- This is Mathlib's literal prodEquiv target, with no family transport.
example (x : CliffordAlgebra ((0 : QuadraticForm R (V R)).prod (0 : QuadraticForm R (V R)))) :
    P (P (CliffordAlgebra.prodEquiv _ _ x)) = CliffordAlgebra.prodEquiv _ _ x :=
  GradedTensorProduct.parity_involutive (G R) (G R) _

section TwoInvertible

variable [Invertible (2 : R)]

lemma tensorCancel (x : T) (hx : (2 : R) • x = 0) : x = 0 := by
  have h := congrArg (fun y : T ↦ (⅟ (2 : R)) • y) hx
  simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h

example : (theta R 0 ᵍ⊗ₜ[R] theta R 1 : T) =
    Cₜ 0 0 (theta R 0 ᵍ⊗ₜ[R] theta R 1) + Cₜ 1 1 (theta R 0 ᵍ⊗ₜ[R] theta R 1) :=
  GradedTensorProduct.eq_even_components (G R) (G R) (tensorCancel R) (pairEven R)

example : (theta R 0 ᵍ⊗ₜ[R] (1 : E R) : T) =
    Cₜ 0 1 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) + Cₜ 1 0 (theta R 0 ᵍ⊗ₜ[R] (1 : E R)) :=
  GradedTensorProduct.eq_odd_components (G R) (G R) (tensorCancel R) (leftOdd R)

example (i : ZMod 2) : G R i =
    (CliffordAlgebra.involute : E R →ₐ[R] E R).parityPiece i :=
  CliffordAlgebra.evenOdd_eq_parityPiece _ (fun x hx ↦ by
    have h := congrArg (fun y : E R ↦ (⅟ (2 : R)) • y) hx
    simpa only [smul_smul, invOf_mul_self, one_smul, smul_zero] using h) i

end TwoInvertible

example : theta ℝ 0 * theta ℝ 1 ≠ 0 := theta_product_ne_zero ℝ
example : theta ℂ 0 * theta ℂ 1 ≠ 0 := theta_product_ne_zero ℂ
example : theta (ZMod 2) 0 * theta (ZMod 2) 1 ≠ 0 := theta_product_ne_zero (ZMod 2)
example : (theta (ZMod 2) 0 ᵍ⊗ₜ[ZMod 2] theta (ZMod 2) 1 :
    G (ZMod 2) ᵍ⊗[ZMod 2] G (ZMod 2)) ≠ 0 := tensor_theta_ne_zero (ZMod 2)

end MathlibExtTest.ExteriorParity

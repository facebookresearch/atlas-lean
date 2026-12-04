/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.WeilTensorProduct
import MathlibExt.LinearAlgebra.ExteriorAlgebra.SuperWeil
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-! Koszul tensor products of super-Weil algebras of different orders and parities: the dual
numbers (order one, an even nilpotent) and the exterior algebra on two odd generators (order two).
Their tensor product has order three, attained by a nonzero product of three augmentation-zero
elements, so the order sum is exact. Iterated and mixed-universe products are also built. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.SuperWeilTensorProduct

section Generic

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]
variable [GradedAlgebra (AlgHom.id R R).parityPiece]

example (f : p.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece)
    (g : q.parityPiece →ₐᵍ[R] (AlgHom.id R R).parityPiece) (x : p.parityPiece ᵍ⊗[R] q.parityPiece) :
    GradedTensorProduct.tensorAugmentation p q f g (GradedTensorProduct.parity p q x) =
      GradedTensorProduct.tensorAugmentation p q f g x :=
  GradedTensorProduct.tensorAugmentation_parity p q f g x

end Generic

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

lemma tmul_ne_zero {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
    {x : V} {y : V'} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℚ] y ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hx
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ hy
  intro h
  have h' := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ TensorProduct.map f g) h
  simp [hf, hg] at h'

/-! ### The dual numbers, of order one -/

abbrev D := TrivSqZeroExt ℚ ℚ

instance : Module.Finite ℚ D := by
  change Module.Finite ℚ (ℚ × ℚ)
  infer_instance

lemma dual_kernel_product (x : Fin 2 → D) (hx : ∀ i, TrivSqZeroExt.fstHom ℚ ℚ ℚ (x i) = 0) :
    (List.ofFn x).prod = 0 := by
  have h0 : (x 0).fst = 0 := hx 0
  have h1 : (x 1).fst = 0 := hx 1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, h0, h1]

def dual : SuperWeilAlgebra ℚ D where
  super := SuperAlgebra.ofCommRing ℚ D
  augmentation := TrivSqZeroExt.fstHom ℚ ℚ ℚ
  augmentation_parity _ := rfl
  moduleFinite := inferInstance
  order := 1
  kernel_products := dual_kernel_product

@[simp]
lemma dual_augmentation (x : D) : dual.augmentation x = x.fst := rfl

lemma eps_ne_zero : (TrivSqZeroExt.inr (1 : ℚ) : D) ≠ 0 := by
  intro h
  have h' := congrArg TrivSqZeroExt.snd h
  norm_num at h'

/-! ### The exterior algebra on two odd generators, of order two -/

abbrev E := ExteriorAlgebra ℚ (Fin 2 → ℚ)

def theta (i : Fin 2) : E := (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra {i}

lemma theta_odd (i : Fin 2) : CliffordAlgebra.involute (theta i) = -theta i := by
  change CliffordAlgebra.involute ((Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra {i}) =
    -((Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra {i})
  simpa only [Finset.card_singleton, pow_one, Units.neg_smul, one_smul] using
    ExteriorAlgebra.involute_basis (Pi.basisFun ℚ (Fin 2)) {i}

lemma theta_mul_ne_zero : theta 0 * theta 1 ≠ 0 := by
  let s : Set.powersetCard (Fin 2) 1 := ⟨{0}, by simp⟩
  let t : Set.powersetCard (Fin 2) 1 := ⟨{1}, by simp⟩
  have hd : Disjoint s.val t.val := by decide
  have h := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℚ (Fin 2)) s t hd
  intro hz
  have hzero : (Set.powersetCard.permOfDisjoint hd).sign •
      (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra (Set.powersetCard.disjUnion hd) = 0 :=
    h.symm.trans hz
  have hc := congrArg (fun x : E ↦ (Set.powersetCard.permOfDisjoint hd).sign⁻¹ • x) hzero
  apply (Pi.basisFun ℚ (Fin 2)).ExteriorAlgebra.ne_zero (Set.powersetCard.disjUnion hd)
  simpa only [smul_smul, inv_mul_cancel, one_smul, smul_zero] using hc

abbrev X : SuperWeilAlgebra ℚ E := ExteriorAlgebra.superWeilAlgebra ℚ (Fin 2 → ℚ)

lemma theta_aug (i : Fin 2) : X.augmentation (theta i) = 0 :=
  AlgHom.apply_eq_zero_of_mem_parityPiece_one _ _
    (ExteriorAlgebra.algebraMapInv_involute ℚ (Fin 2 → ℚ))
    (by rw [AlgHom.mem_parityPiece_one]; exact theta_odd i)

/-! ### The tensor product, of order three -/

abbrev DX := dual.tensorProduct X

local notation "T" => dual.super.parity.parityPiece ᵍ⊗[ℚ] X.super.parity.parityPiece

example : DX.order = 3 := by
  rw [SuperWeilAlgebra.tensorProduct_order]
  change 1 + Module.finrank ℚ (Fin 2 → ℚ) = 3
  rw [Module.finrank_fin_fun]

example (a : D) (b : E) : DX.augmentation (a ᵍ⊗ₜ[ℚ] b) = a.fst * ExteriorAlgebra.algebraMapInv b :=
  SuperWeilAlgebra.tensorProduct_augmentation_tmul _ _ a b

-- An even nilpotent tensored with an odd generator is odd.
example : DX.super.parity (TrivSqZeroExt.inr 1 ᵍ⊗ₜ[ℚ] theta 0 : T) =
    -(TrivSqZeroExt.inr 1 ᵍ⊗ₜ[ℚ] theta 0 : T) := by
  rw [SuperWeilAlgebra.tensorProduct_parity_tmul]
  change (TrivSqZeroExt.inr 1 : D) ᵍ⊗ₜ[ℚ] CliffordAlgebra.involute (theta 0) = _
  rw [theta_odd]
  simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]

example (x : T) : DX.augmentation (DX.super.parity x) = DX.augmentation x :=
  DX.augmentation_parity x

/-- The three augmentation-zero elements `ε ⊗ 1`, `1 ⊗ θ₀` and `1 ⊗ θ₁`. -/
def sharp : Fin 3 → T :=
  ![TrivSqZeroExt.inr 1 ᵍ⊗ₜ[ℚ] 1, 1 ᵍ⊗ₜ[ℚ] theta 0, 1 ᵍ⊗ₜ[ℚ] theta 1]

lemma sharp_aug (i : Fin 3) : DX.augmentation (sharp i) = 0 := by
  fin_cases i <;> simp [sharp, theta_aug]

lemma sharp_prod :
    (List.ofFn sharp).prod = (TrivSqZeroExt.inr 1 ᵍ⊗ₜ[ℚ] (theta 0 * theta 1) : T) := by
  have h1 : ((1 : D) ᵍ⊗ₜ[ℚ] theta 0 : T) * (1 ᵍ⊗ₜ[ℚ] theta 1) = 1 ᵍ⊗ₜ[ℚ] (theta 0 * theta 1) := by
    have h := map_mul (GradedTensorProduct.includeRight dual.super.parity.parityPiece
      X.super.parity.parityPiece) (theta 0) (theta 1)
    simpa only [GradedTensorProduct.includeRight_apply] using h.symm
  simp only [sharp, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [h1, GradedTensorProduct.tmul_one_mul_one_tmul]

-- The order three is exact: this ordered product of three kernel elements is nonzero.
example : (List.ofFn sharp).prod ≠ 0 := by
  rw [sharp_prod]
  exact tmul_ne_zero eps_ne_zero theta_mul_ne_zero

-- Every ordered product of four kernel elements vanishes.
example (x : Fin 4 → T) (hx : ∀ i, DX.augmentation (x i) = 0) : (List.ofFn x).prod = 0 := by
  have h := DX.kernel_products
  rw [show DX.order = 3 by
    rw [SuperWeilAlgebra.tensorProduct_order]
    change 1 + Module.finrank ℚ (Fin 2 → ℚ) = 3
    rw [Module.finrank_fin_fun]] at h
  exact h x hx

-- The Koszul tensor of the two factors is supercommutative on odd tensors.
example : ((1 : D) ᵍ⊗ₜ[ℚ] theta 0 : T) * (1 ᵍ⊗ₜ[ℚ] theta 1) =
    -(((1 : D) ᵍ⊗ₜ[ℚ] theta 1 : T) * (1 ᵍ⊗ₜ[ℚ] theta 0)) := by
  refine DX.super.odd_anticomm _ _ ?_ ?_ <;>
    · rw [SuperWeilAlgebra.tensorProduct_parity_tmul]
      change (dual.super.parity 1) ᵍ⊗ₜ[ℚ] CliffordAlgebra.involute (theta _) = _
      rw [theta_odd, map_one]
      simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]

/-! ### Iterated and mixed-universe products -/

example : (DX.tensorProduct dual).order = 4 := by
  rw [SuperWeilAlgebra.tensorProduct_order, SuperWeilAlgebra.tensorProduct_order]
  change 1 + Module.finrank ℚ (Fin 2 → ℚ) + 1 = 4
  rw [Module.finrank_fin_fun]

/-- An exterior algebra whose carrier lies in `Type 1`. -/
abbrev XU : SuperWeilAlgebra ℚ (ExteriorAlgebra ℚ (ULift.{1} (Fin 2 → ℚ))) :=
  ExteriorAlgebra.superWeilAlgebra ℚ (ULift.{1} (Fin 2 → ℚ))

example : (dual.tensorProduct XU).order = 3 := by
  rw [SuperWeilAlgebra.tensorProduct_order]
  change 1 + Module.finrank ℚ (ULift.{1} (Fin 2 → ℚ)) = 3
  rw [finrank_ulift, Module.finrank_fin_fun]

example (a : D) (m : ULift.{1} (Fin 2 → ℚ)) :
    (dual.tensorProduct XU).augmentation (a ᵍ⊗ₜ[ℚ] ExteriorAlgebra.ι ℚ m) = 0 := by
  rw [SuperWeilAlgebra.tensorProduct_augmentation_tmul]
  change a.fst * ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℚ m) = 0
  rw [ExteriorAlgebra.algebraMapInv_ι ℚ (ULift.{1} (Fin 2 → ℚ)), mul_zero]

end MathlibExtTest.SuperWeilTensorProduct

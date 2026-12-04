/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.TensorFiltration
import MathlibExt.LinearAlgebra.ExteriorAlgebra.SuperWeil
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-! Clients of the total augmentation filtration: the generic API over a commutative ring,
homogeneity of an augmentation filtration over the integers (where two is not invertible), the
failure of odd-element vanishing without a parity grading in characteristic two, and the
filtration of the Koszul tensor of exterior algebras on one and on two odd generators. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.TensorFiltration

section Generic

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (p : A →ₐ[R] A) (q : B →ₐ[R] B)
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]
variable (ε : A →ₐ[R] R) (δ : B →ₐ[R] R)

local notation "T" => p.parityPiece ᵍ⊗[R] q.parityPiece
local notation "F" => GradedTensorProduct.tensorFiltration p q ε δ

example (hδ : ∀ x, δ (q x) = δ x) {x : B} (hx : x ∈ q.parityPiece 1) : δ x = 0 :=
  δ.apply_eq_zero_of_mem_parityPiece_one q hδ hx

example (hδ : ∀ x, δ (q x) = δ x) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous q.parityPiece :=
  δ.augmentationIdealFiltration_isHomogeneous q hδ n

example {n : ℕ} (h : RingHom.ker ε.toRingHom ^ (n + 1) = ⊥) (x : Fin (n + 1) → A)
    (hx : ∀ i, ε (x i) = 0) : (List.ofFn x).prod = 0 :=
  ε.list_ofFn_prod_eq_zero_of_pow_eq_bot h x hx

example {U U' : Submodule R A} {V V' : Submodule R B} (hU : U ≤ U') (hV : V ≤ V') :
    GradedTensorProduct.tensorSubmodule p q U V ≤ GradedTensorProduct.tensorSubmodule p q U' V' :=
  GradedTensorProduct.tensorSubmodule_mono p q hU hV

example (V : Submodule R B) : GradedTensorProduct.tensorSubmodule p q (⊥ : Submodule R A) V = ⊥ :=
  by simp

example (U : Submodule R A) : GradedTensorProduct.tensorSubmodule p q U (⊥ : Submodule R B) = ⊥ :=
  by simp

example (a : A) (b : B) (hb : δ b = 0) : (a ᵍ⊗ₜ[R] b : T) ∈ F 1 := by
  refine GradedTensorProduct.tensorSubmodule_le_tensorFiltration p q ε δ (i := 0) (j := 1) rfl
    (GradedTensorProduct.tmul_mem_tensorSubmodule p q _ _ ?_ ?_)
  · rw [AlgHom.augmentationIdealFiltration_zero]
    exact Submodule.mem_top
  · rw [δ.augmentationIdealFiltration_eq_kernel_pow one_ne_zero, pow_one]
    exact hb

example (hε : ∀ x, ε (p x) = ε x) (hδ : ∀ x, δ (q x) = δ x) (m n : ℕ) : F m * F n ≤ F (m + n) :=
  GradedTensorProduct.tensorFiltration_mul_le p q ε δ hε hδ m n

example (hε : ∀ x, ε (p x) = ε x) (hδ : ∀ x, δ (q x) = δ x) (n : ℕ) : F 1 ^ n ≤ F n :=
  GradedTensorProduct.tensorFiltration_one_pow_le p q ε δ hε hδ n

example {m n : ℕ} (hA : RingHom.ker ε.toRingHom ^ (m + 1) = ⊥)
    (hB : RingHom.ker δ.toRingHom ^ (n + 1) = ⊥) : F (m + n + 1) = ⊥ :=
  GradedTensorProduct.tensorFiltration_eq_bot p q ε δ hA hB

example (τ : T →ₗ[R] R) (hτ : ∀ a b, τ (a ᵍ⊗ₜ[R] b) = ε a * δ b) : F 1 = LinearMap.ker τ :=
  GradedTensorProduct.tensorFiltration_one p q ε δ τ hτ

example (hε : ∀ x, ε (p x) = ε x) (hδ : ∀ x, δ (q x) = δ x) (τ : T →ₐ[R] R)
    (hτ : ∀ a b, τ (a ᵍ⊗ₜ[R] b) = ε a * δ b) {m n : ℕ}
    (hA : RingHom.ker ε.toRingHom ^ (m + 1) = ⊥) (hB : RingHom.ker δ.toRingHom ^ (n + 1) = ⊥) :
    RingHom.ker τ.toRingHom ^ (m + n + 1) = ⊥ :=
  GradedTensorProduct.ker_pow_eq_bot p q ε δ hε hδ τ hτ hA hB

end Generic

section Integers

/-! Over `ℤ` two is not invertible. The native even/odd grading of an exterior algebra over `ℤ`
agrees with the parity eigenspaces, since the algebra is free, and is transported to them. -/

abbrev EZ := ExteriorAlgebra ℤ (Fin 2 → ℤ)

instance : Module.Free ℤ EZ := Module.Free.of_basis (Pi.basisFun ℤ (Fin 2)).ExteriorAlgebra

lemma cancelTwo (x : EZ) (hx : (2 : ℤ) • x = 0) : x = 0 :=
  (smul_eq_zero_iff_right (by norm_num : (2 : ℤ) ≠ 0)).mp hx

lemma evenOdd_eq : CliffordAlgebra.evenOdd (0 : QuadraticForm ℤ (Fin 2 → ℤ)) =
    (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece :=
  funext (CliffordAlgebra.evenOdd_eq_parityPiece _ cancelTwo)

@[instance_reducible]
def integerGrading : GradedAlgebra (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece :=
  evenOdd_eq ▸ CliffordAlgebra.gradedAlgebra (0 : QuadraticForm ℤ (Fin 2 → ℤ))

local instance : GradedAlgebra (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece :=
  integerGrading

example : ¬ IsUnit (2 : ℤ) := by decide

-- The augmentation filtration of the integral exterior algebra is homogeneous in every degree.
example (n : ℕ) :
    ((ExteriorAlgebra.algebraMapInv : EZ →ₐ[ℤ] ℤ).augmentationIdealFiltration n).IsHomogeneous
      (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece :=
  AlgHom.augmentationIdealFiltration_isHomogeneous _ _
    (ExteriorAlgebra.algebraMapInv_involute ℤ (Fin 2 → ℤ)) n

-- An element killed by the augmentation splits into two killed pieces, with no inverse of two.
example (x : EZ)
    (hx : x ∈ (ExteriorAlgebra.algebraMapInv : EZ →ₐ[ℤ] ℤ).augmentationIdealFiltration 1)
    (i : ZMod 2) :
    ExteriorAlgebra.algebraMapInv
      (DirectSum.decompose (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece x i : EZ) = 0 := by
  have h := AlgHom.augmentationIdealFiltration_isHomogeneous _ _
    (ExteriorAlgebra.algebraMapInv_involute ℤ (Fin 2 → ℤ)) 1 i hx
  rwa [AlgHom.augmentationIdealFiltration_eq_kernel_pow _ one_ne_zero, pow_one,
    LinearMap.mem_ker] at h

example (m : Fin 2 → ℤ) : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℤ m : EZ) = 0 :=
  AlgHom.apply_eq_zero_of_mem_parityPiece_one _ _
    (ExteriorAlgebra.algebraMapInv_involute ℤ (Fin 2 → ℤ))
    (by rw [AlgHom.mem_parityPiece_one]; exact CliffordAlgebra.involute_ι m)

end Integers

section CharacteristicTwo

/-! Without a grading of the parity eigenspaces, a parity-invariant augmentation need not kill the
elements negated by parity: in characteristic two the identity of `ZMod 2` negates `1`. -/

example : (1 : ZMod 2) ∈ (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece 1 ∧
    (AlgHom.id (ZMod 2) (ZMod 2)) 1 ≠ 0 := by
  rw [AlgHom.mem_parityPiece_one]
  decide

-- Hence these eigenspaces carry no grading.
example : IsEmpty (GradedAlgebra (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece) := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : (1 : ZMod 2) ∈ (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece 1 := by
    rw [AlgHom.mem_parityPiece_one]
    decide
  exact one_ne_zero (@AlgHom.apply_eq_zero_of_mem_parityPiece_one _ _ _ _ _
    (AlgHom.id (ZMod 2) (ZMod 2)) (AlgHom.id (ZMod 2) (ZMod 2)) h (fun _ ↦ rfl) _ h1)

end CharacteristicTwo

section Exterior

/-! The Koszul tensor of the exterior algebras on one and on two odd generators over `ℚ`. Their
augmentation ideals vanish in degrees two and three, and the total filtration vanishes in degree
`1 + 2 + 1 = 4`. -/

local instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

abbrev E (n : ℕ) := ExteriorAlgebra ℚ (Fin n → ℚ)

abbrev P (n : ℕ) : E n →ₐ[ℚ] E n := CliffordAlgebra.involute

abbrev aug (n : ℕ) : E n →ₐ[ℚ] ℚ := ExteriorAlgebra.algebraMapInv

lemma aug_ker_pow (n : ℕ) : RingHom.ker (aug n).toRingHom ^ (n + 1) = ⊥ := by
  have h := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (Pi.basisFun ℚ (Fin n))
    (Pi.basisFun ℚ (Fin n)).span_eq
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

example : GradedTensorProduct.tensorFiltration (P 1) (P 2) (aug 1) (aug 2) (1 + 2 + 1) = ⊥ :=
  GradedTensorProduct.tensorFiltration_eq_bot (P 1) (P 2) (aug 1) (aug 2) (m := 1) (n := 2)
    (aug_ker_pow 1) (aug_ker_pow 2)

/-- The augmentations as graded maps to the scalar identity-parity grading. -/
abbrev augG (n : ℕ) : (P n).parityPiece →ₐᵍ[ℚ] (AlgHom.id ℚ ℚ).parityPiece :=
  AlgHom.toParityGradedHom _ _ (aug n) (ExteriorAlgebra.algebraMapInv_involute ℚ _)

/-- The tensor augmentation `a ⊗ b ↦ aug a * aug b`. -/
abbrev tau := GradedTensorProduct.tensorAugmentation (P 1) (P 2) (augG 1) (augG 2)

example : GradedTensorProduct.tensorFiltration (P 1) (P 2) (aug 1) (aug 2) 1 =
    LinearMap.ker tau.toLinearMap :=
  GradedTensorProduct.tensorFiltration_one _ _ _ _ _ fun _ _ ↦ rfl

example : RingHom.ker tau.toRingHom ^ (1 + 2 + 1) = ⊥ :=
  GradedTensorProduct.ker_pow_eq_bot _ _ _ _ (ExteriorAlgebra.algebraMapInv_involute ℚ _)
    (ExteriorAlgebra.algebraMapInv_involute ℚ _) _ (fun _ _ ↦ rfl) (m := 1) (n := 2) (aug_ker_pow 1)
    (aug_ker_pow 2)

end Exterior

end MathlibExtTest.TensorFiltration

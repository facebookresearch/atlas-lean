/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientNormalization

/-!
# The canonical Cartan contraction anticommutes with b

The published raw Cartan contraction is defined by signed cyclic
rotation, coefficient-head differentiation and the first face.
Its actual tensor formula is the same signed last-factor corner
of the native derivation coefficient extension. The ordinary
regular and symmetric coefficient boundaries agree on their
common tensor objects.

These two joins earn b e+e b=0 for the existing raw operator.
The existing normalized operator is the unique quotient descent,
so the same law holds with the actual normalized differential.
The algebra and scalar universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

attribute [local instance] Module.oppositeOfCommutingAction
  Module.oppositeOfCommutingAction_actionsComm Module.oppositeOfCommutingAction_smulComm
  Module.oppositeOfCommutingAction_isScalarTower

/-- The existing regular boundary is the ordinary symmetric coefficient boundary on the same tensors. -/
theorem regular_boundary_eq (n : ℕ) :
    (NonUnital.bComplex k A).d (n + 1) n = (Symmetric.chainComplex k A A).d (n + 1) n := by
  have hl : NonUnitalAlgHom.lmul k A = CoefficientExtension.leftBase k A A := by
    ext a m
    rfl
  have hr : NonUnital.regularRight (k := k) (A := A) = CoefficientExtension.rightBase k A A := by
    ext a m
    change m * a.unop = a.unop * m
    exact mul_comm _ _
  rw [← CoefficientExtension.base_boundary k A A n]
  dsimp only [NonUnital.bComplex, CoefficientExtension.baseComplex]
  rw [hl, hr]

/-- The canonical cyclic definition is exactly the signed native coefficient-extension contraction. -/
theorem contraction_eq_coefficient (D : Derivation k A A) (n : ℕ) :
    contraction k A D n = Coefficients.contraction k A A D n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  rw [UnitInsertion.contraction_word, Coefficients.contraction_tprod]
  simp only [word, smul_eq_mul]
  rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ, mul_neg_one, neg_smul]

/-- The existing regular contraction anticommutes with the actual native Hochschild boundary in every degree. -/
theorem contraction_b_anticomm (D : Derivation k A A) (n : ℕ) :
    (NonUnital.bComplex k A).d (n + 2) (n + 1) ≫ contraction k A D n +
      contraction k A D (n + 1) ≫ (NonUnital.bComplex k A).d (n + 1) n = 0 := by
  rw [regular_boundary_eq, regular_boundary_eq, contraction_eq_coefficient,
    contraction_eq_coefficient]
  exact Coefficients.contraction_b k A A D n

/-- The new coefficient projection is the existing regular normalization component. -/
theorem coefficient_normalization_eq (n : ℕ) :
    Coefficients.normalization k A A n = normalization k A n := rfl

/-- The existing normalized Cartan contraction is the actual coefficient-quotient contraction. -/
theorem normalizedContraction_eq_coefficient (D : Derivation k A A) (n : ℕ) :
    normalizedContraction k A D n = Coefficients.normalizedContraction k A A D n := by
  apply Coefficients.normalizedContraction_unique k A A D n
  rw [coefficient_normalization_eq, coefficient_normalization_eq,
    ← contraction_eq_coefficient, normalization_contraction]

/-- The actual normalized Cartan contraction anticommutes with the existing normalized Hochschild differential. -/
theorem normalizedContraction_b_anticomm (D : Derivation k A A) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).d (n + 2) (n + 1) ≫ normalizedContraction k A D n +
      normalizedContraction k A D (n + 1) ≫ (Symmetric.normalizedChainComplex k A A).d (n + 1) n = 0 := by
  rw [normalizedContraction_eq_coefficient, normalizedContraction_eq_coefficient]
  exact Coefficients.normalizedContraction_b k A A D n

/-- The actual regular graded commutator evaluates to zero, including both potentially nonzero terms. -/
theorem contraction_b_anticomm_apply (D : Derivation k A A) (n : ℕ)
    (x : NonUnital.chainLevel k A A (n + 2)) :
    (contraction k A D n).hom ((NonUnital.bComplex k A).d (n + 2) (n + 1) x) +
      (NonUnital.bComplex k A).d (n + 1) n ((contraction k A D (n + 1)).hom x) = 0 :=
  ConcreteCategory.congr_hom (contraction_b_anticomm k A D n) x

/-- The normalized graded commutator has its actual componentwise vanishing equation. -/
theorem normalizedContraction_b_anticomm_apply (D : Derivation k A A) (n : ℕ)
    (x : (Symmetric.normalizedChainComplex k A A).X (n + 2)) :
    (normalizedContraction k A D n).hom
        ((Symmetric.normalizedChainComplex k A A).d (n + 2) (n + 1) x) +
      (Symmetric.normalizedChainComplex k A A).d (n + 1) n
        ((normalizedContraction k A D (n + 1)).hom x) = 0 :=
  ConcreteCategory.congr_hom (normalizedContraction_b_anticomm k A D n) x

end ModuleCat.Algebra.Hochschild.Cartan

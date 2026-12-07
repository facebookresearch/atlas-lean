/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientNormalization
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricDegreeOneDerivations

/-!
# Degree-one contraction and the canonical derivation reader

The degree-zero tensor power is the scalar module. Under that
native identification, the new coefficient contraction C₁→C₀
is exactly the existing derivation reader C₁→M. The same join
holds for normalized chains, using the actual unit quotient and
the canonical normalized reader.

These are identifications of constructed maps on tensor objects;
they require no homology comparison as an input.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.Coefficients

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The native degree-zero coefficient equivalence, retaining M. -/
def zeroCoefficientEquiv : M ⊗[k] TensorPower k 0 A ≃ₗ[k] M :=
  (TensorProduct.congr (LinearEquiv.refl k M) (TensorPower.zeroEquiv k A)).trans
    (TensorProduct.rid k M)

/-- An actual empty-tail coefficient word is identified with its coefficient. -/
@[simp]
theorem zeroCoefficientEquiv_tprod (m : M) (a : Fin 0 → A) :
    zeroCoefficientEquiv k A M (m ⊗ₜ[k] PiTensorProduct.tprod k a) = m := by
  simp [zeroCoefficientEquiv, TensorPower.zeroEquiv, PiTensorProduct.isEmptyEquiv_apply_tprod,
    TensorProduct.rid_tmul]

/-- The normalized degree-zero coefficient equivalence uses the actual quotient-tail carrier. -/
def normalizedZeroCoefficientEquiv :
    M ⊗[k] TensorPower k 0 (ModuleCat.Algebra.Hochschild.quotientCarrier k A) ≃ₗ[k] M :=
  (TensorProduct.congr (LinearEquiv.refl k M)
    (TensorPower.zeroEquiv k (ModuleCat.Algebra.Hochschild.quotientCarrier k A))).trans
      (TensorProduct.rid k M)

/-- An empty normalized tensor tail leaves the actual coefficient unchanged. -/
@[simp]
theorem normalizedZeroCoefficientEquiv_tprod (m : M)
    (a : Fin 0 → ModuleCat.Algebra.Hochschild.quotientCarrier k A) :
    normalizedZeroCoefficientEquiv k A M (m ⊗ₜ[k] PiTensorProduct.tprod k a) = m := by
  simp [normalizedZeroCoefficientEquiv, TensorPower.zeroEquiv,
    PiTensorProduct.isEmptyEquiv_apply_tprod, TensorProduct.rid_tmul]

/-- The native degree-zero normalization map agrees with the coefficient identification. -/
theorem normalization_zeroCoefficientEquiv :
    (normalizedZeroCoefficientEquiv k A M).toLinearMap.comp (normalization k A M 0).hom =
      (zeroCoefficientEquiv k A M).toLinearMap := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  change normalizedZeroCoefficientEquiv k A M
      ((normalization k A M 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a)) =
    zeroCoefficientEquiv k A M (m ⊗ₜ[k] PiTensorProduct.tprod k a)
  rw [normalization_tprod, normalizedZeroCoefficientEquiv_tprod, zeroCoefficientEquiv_tprod]

/-- The actual degree-one contraction is the existing symmetric derivation reader under the empty-tail equivalence. -/
theorem contraction_zero_reader (D : Derivation k A A) :
    (zeroCoefficientEquiv k A M).toLinearMap.comp (contraction k A M D 0).hom =
      Symmetric.degreeOneDerivation k A M D := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  rw [LinearMap.comp_apply, contraction_zero_tprod, zeroCoefficientEquiv_tprod,
    Symmetric.degreeOneDerivation_tprod]

/-- The native normalized reader is the degree-one normalized contraction under the same coefficient identification. -/
theorem normalizedContraction_zero_reader (D : Derivation k A A) :
    (normalizedZeroCoefficientEquiv k A M).toLinearMap.comp
        (normalizedContraction k A M D 0).hom =
      Symmetric.normalizedDegreeOneDerivation k A M D := by
  apply TensorPower.coefficientQuotientMap_cancel
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A) M 1
  rw [← normalization_hom]
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have h := ConcreteCategory.congr_hom (normalization_contraction k A M D 0)
    (m ⊗ₜ[k] PiTensorProduct.tprod k a)
  simp only [LinearMap.comp_apply]
  rw [h, contraction_zero_tprod, normalization_tprod, normalizedZeroCoefficientEquiv_tprod,
    normalization_tprod, Symmetric.normalizedDegreeOneDerivation_tprod]

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients

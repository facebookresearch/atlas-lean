/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientAlgebraLinearity

/-!
# Linearity in the contracting derivation

Contraction depends linearly on the supplied derivation. The raw
equations follow from its actual last-factor tensor formula, and
the quotient projection gives the corresponding equations for
normalized contraction. These operators use the original signed
coefficient action in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.Coefficients

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The zero derivation gives the zero actual coefficient contraction. -/
@[simp]
theorem contraction_zero (n : ℕ) : contraction k A M (0 : Derivation k A A) n = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [contraction_tprod, zero_apply, zero_smul, TensorProduct.zero_tmul,
    smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- Addition of derivations gives addition of the actual coefficient contractions. -/
theorem contraction_add (D E : Derivation k A A) (n : ℕ) :
    contraction k A M (D + E) n = contraction k A M D n + contraction k A M E n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [contraction_tprod, add_apply, add_smul, TensorProduct.add_tmul, smul_add,
    ModuleCat.hom_add, LinearMap.add_apply]

/-- Ground scalars multiply the actual contraction without changing its degree sign. -/
theorem contraction_smul (r : k) (D : Derivation k A A) (n : ℕ) :
    contraction k A M (r • D) n = r • contraction k A M D n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [contraction_tprod, smul_apply, smul_assoc, TensorProduct.smul_tmul',
    ModuleCat.hom_smul, LinearMap.smul_apply]
  rw [smul_comm]

/-- The actual coefficient contraction is a ground-linear function of the derivation. -/
def contractionLinearMap (n : ℕ) : Derivation k A A →ₗ[k]
    ((Symmetric.chainComplex k A M).X (n + 1) →ₗ[k] (Symmetric.chainComplex k A M).X n) where
  toFun D := (contraction k A M D n).hom
  map_add' D E := congrArg ModuleCat.Hom.hom (contraction_add k A M D E n)
  map_smul' r D := congrArg ModuleCat.Hom.hom (contraction_smul k A M r D n)

/-- The actual normalized contraction vanishes for the zero derivation. -/
@[simp]
theorem normalizedContraction_zero (n : ℕ) :
    normalizedContraction k A M (0 : Derivation k A A) n = 0 := by
  apply (cancel_epi (normalization k A M (n + 1))).1
  rw [normalization_contraction, contraction_zero, zero_comp, comp_zero]

/-- Addition of derivations gives addition of the actual quotient contractions. -/
theorem normalizedContraction_add (D E : Derivation k A A) (n : ℕ) :
    normalizedContraction k A M (D + E) n =
      normalizedContraction k A M D n + normalizedContraction k A M E n := by
  apply (cancel_epi (normalization k A M (n + 1))).1
  rw [comp_add, normalization_contraction, normalization_contraction,
    normalization_contraction, contraction_add, add_comp]

/-- Ground scalars also multiply the actual normalized contraction. -/
theorem normalizedContraction_smul (r : k) (D : Derivation k A A) (n : ℕ) :
    normalizedContraction k A M (r • D) n = r • normalizedContraction k A M D n := by
  apply (cancel_epi (normalization k A M (n + 1))).1
  rw [Linear.comp_smul, normalization_contraction, normalization_contraction,
    contraction_smul, Linear.smul_comp]

/-- The normalized quotient contraction is a ground-linear function of the actual derivation. -/
def normalizedContractionLinearMap (n : ℕ) : Derivation k A A →ₗ[k]
    ((Symmetric.normalizedChainComplex k A M).X (n + 1) →ₗ[k]
      (Symmetric.normalizedChainComplex k A M).X n) where
  toFun D := (normalizedContraction k A M D n).hom
  map_add' D E := congrArg ModuleCat.Hom.hom (normalizedContraction_add k A M D E n)
  map_smul' r D := congrArg ModuleCat.Hom.hom (normalizedContraction_smul k A M r D n)

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients

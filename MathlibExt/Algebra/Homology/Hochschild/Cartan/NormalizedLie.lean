/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectiveWindow

/-!
# The Lie derivative on normalized tensor coordinates

D kills the scalar-unit submodule, hence induces an operator on A/(k·1).
The normalized Lie derivative differentiates the coefficient head and
each quotient tail. It is the uniquely determined degreewise descent
of the raw Lie derivative through the existing normalization projection.

The coefficient-head action is only k-linear. No A-linearity of D or
cyclic rotation on quotient tails is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The quotient-tail derivative is earned from the existing derivation reader and unit quotient. -/
def quotientDerivative (D : Derivation k A A) :
    ModuleCat.Algebra.Hochschild.quotientCarrier k A →ₗ[k]
      ModuleCat.Algebra.Hochschild.quotientCarrier k A :=
  (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ.comp
    (Symmetric.quotientDerivation k A D)

/-- The quotient derivative is the actual derivative of each represented tail. -/
@[simp]
theorem quotientDerivative_mkQ (D : Derivation k A A) (a : A) :
    quotientDerivative k A D ((ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ a) =
      (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (D a) := by
  rw [quotientDerivative, LinearMap.comp_apply, Symmetric.quotientDerivation_mkQ]

/-- The quotient map intertwines the original and quotient derivatives as linear maps. -/
theorem quotientDerivative_naturality (D : Derivation k A A) :
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ.comp D.toLinearMap =
      (quotientDerivative k A D).comp (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ := by
  ext a
  exact (quotientDerivative_mkQ k A D a).symm

/-- The normalized degreewise Lie derivative retains the coefficient and every quotient-tail action. -/
def normalizedLieDerivative (D : Derivation k A A) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).X n ⟶ (Symmetric.normalizedChainComplex k A A).X n :=
  ModuleCat.ofHom
    (TensorProduct.map D.toLinearMap LinearMap.id +
      TensorProduct.map LinearMap.id (TensorDerivation.sum (quotientDerivative k A D) n))

/-- The normalized operator is the literal factorwise derivative on quotient coordinates. -/
theorem normalizedLieDerivative_tprod (D : Derivation k A A) (n : ℕ) (m : A)
    (a : Fin n → ModuleCat.Algebra.Hochschild.quotientCarrier k A) :
    (normalizedLieDerivative k A D n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      D m ⊗ₜ[k] PiTensorProduct.tprod k a +
        ∑ i : Fin n, m ⊗ₜ[k] PiTensorProduct.tprod k
          (Function.update a i (quotientDerivative k A D (a i))) := by
  simp [normalizedLieDerivative, TensorDerivation.sum_tprod, TensorProduct.tmul_sum]

/-- Normalization intertwines the actual raw and quotient-tail Lie derivatives in every degree. -/
@[reassoc]
theorem normalization_lieDerivative (D : Derivation k A A) (n : ℕ) :
    normalization k A n ≫ normalizedLieDerivative k A D n =
      lieDerivative k A D n ≫ normalization k A n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, lieDerivative_tprod,
    normalization_word, normalizedLieDerivative_tprod, map_add, map_sum, quotientDerivative_mkQ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- The existing normalization map is an epimorphism in each actual tensor degree. -/
instance normalization_epi (n : ℕ) : Epi (normalization k A n) := by
  rw [ModuleCat.epi_iff_surjective]
  rw [normalization, Symmetric.nativeNormalizationProjection_f]
  exact Symmetric.algebraNormalizationLevelMap_surjective k A A n

/-- The degreewise normalized Lie operator is the unique actual descent of its raw operator. -/
theorem normalizedLieDerivative_unique (D : Derivation k A A) (n : ℕ)
    (f : (Symmetric.normalizedChainComplex k A A).X n ⟶ (Symmetric.normalizedChainComplex k A A).X n)
    (hf : normalization k A n ≫ f = lieDerivative k A D n ≫ normalization k A n) :
    f = normalizedLieDerivative k A D n := by
  apply (cancel_epi (normalization k A n)).1
  rw [hf, normalization_lieDerivative]

/-- The connective Cartan sum is the existing projection followed by its earned normalized Lie descent. -/
@[reassoc]
theorem cartan_one_as_normalized_lie (D : Derivation k A A) :
    cartanOne k A D ≫ normalization k A 1 =
      normalization k A 1 ≫ normalizedLieDerivative k A D 1 := by
  rw [cartan_one_normalized, normalization_lieDerivative]

/-- For regular coefficients, degree-one contraction agrees with the existing derivation functional
after deleting the scalar tensor tail. -/
theorem contraction_zero_degreeOneReader (D : Derivation k A A) (a b : A) :
    (contraction k A D 0).hom (wordOne k A a b) =
      wordZero k A (Symmetric.degreeOneDerivation k A A D (wordOne k A a b)) := by
  rw [contraction_zero_tprod, Symmetric.degreeOneDerivation_tprod]
  rfl

end ModuleCat.Algebra.Hochschild.Cartan

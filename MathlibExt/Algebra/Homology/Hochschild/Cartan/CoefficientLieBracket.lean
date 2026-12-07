/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieNaturality

/-!
# The earned connection bracket acts through the tensor Lie operators

Coefficient-head operators commute with tail operators. The native
tensor-factor sum preserves the commutator of algebra derivations.
These two facts identify the full coefficient Lie commutator with
the operator of the earned bracket connection, on raw and normalized
chains and their actual homology objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- On the native tensor product, head and tail cross terms cancel in the full commutator. -/
theorem tensor_commutator (n : ℕ) (c e : M →ₗ[k] M)
    (D E : TensorPower k n A →ₗ[k] TensorPower k n A) :
    (TensorProduct.map c LinearMap.id + TensorProduct.map LinearMap.id D).comp
        (TensorProduct.map e LinearMap.id + TensorProduct.map LinearMap.id E) -
      (TensorProduct.map e LinearMap.id + TensorProduct.map LinearMap.id E).comp
        (TensorProduct.map c LinearMap.id + TensorProduct.map LinearMap.id D) =
      TensorProduct.map (c.comp e - e.comp c) LinearMap.id +
        TensorProduct.map LinearMap.id (D.comp E - E.comp D) := by
  apply TensorProduct.ext'
  intro m a
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub]
  abel

/-- The actual coefficient Lie commutator is the operator of the earned connection bracket. -/
theorem operator_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) (n : ℕ) :
    coefficientLie k A M E e n ≫ coefficientLie k A M D c n -
      coefficientLie k A M D c n ≫ coefficientLie k A M E e n =
        coefficientLie k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) n := by
  apply ModuleCat.hom_ext
  change (TensorProduct.map c.map LinearMap.id + TensorProduct.map LinearMap.id
      (TensorDerivation.sum D.toLinearMap n)).comp
      (TensorProduct.map e.map LinearMap.id + TensorProduct.map LinearMap.id
        (TensorDerivation.sum E.toLinearMap n)) -
    (TensorProduct.map e.map LinearMap.id + TensorProduct.map LinearMap.id
      (TensorDerivation.sum E.toLinearMap n)).comp
      (TensorProduct.map c.map LinearMap.id + TensorProduct.map LinearMap.id
        (TensorDerivation.sum D.toLinearMap n)) =
    TensorProduct.map (c.map.comp e.map - e.map.comp c.map) LinearMap.id +
      TensorProduct.map LinearMap.id (TensorDerivation.sum (⁅D, E⁆).toLinearMap n)
  simpa only [tensor_commutator, TensorDerivation.sum_commutator]

/-- The same earned bracket equation holds for the actual normalized coefficient Lie operators. -/
theorem normalized_operator_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) (n : ℕ) :
    coefficientNormalizedLie k A M E e n ≫ coefficientNormalizedLie k A M D c n -
      coefficientNormalizedLie k A M D c n ≫ coefficientNormalizedLie k A M E e n =
        coefficientNormalizedLie k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) n := by
  apply (cancel_epi (Coefficients.normalization k A M n)).1
  simp only [comp_sub, Category.assoc]
  rw [normalization_assoc, normalization, normalization_assoc, normalization, normalization]
  have h := congrArg (fun f => f ≫ Coefficients.normalization k A M n)
    (operator_commutator k A M D E c e n)
  simpa only [sub_comp, Category.assoc] using h

/-- The earned raw Lie chain maps preserve the actual connection bracket. -/
theorem chainMap_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) :
    chainMap k A M E e ≫ chainMap k A M D c - chainMap k A M D c ≫ chainMap k A M E e =
      chainMap k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact operator_commutator k A M D E c e n

/-- The normalized Lie chain maps preserve that same earned connection bracket. -/
theorem normalizedChainMap_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) :
    normalizedChainMap k A M E e ≫ normalizedChainMap k A M D c -
      normalizedChainMap k A M D c ≫ normalizedChainMap k A M E e =
        normalizedChainMap k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact normalized_operator_commutator k A M D E c e n

/-- The actual raw Hochschild homology operators preserve the earned coefficient connection bracket. -/
theorem homologyMap_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) (n : ℕ) :
    homologyMap k A M E e n ≫ homologyMap k A M D c n -
      homologyMap k A M D c n ≫ homologyMap k A M E e n =
        homologyMap k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) n := by
  change (HomologicalComplex.homologyFunctor _ _ n).map (chainMap k A M E e) ≫
      (HomologicalComplex.homologyFunctor _ _ n).map (chainMap k A M D c) -
    (HomologicalComplex.homologyFunctor _ _ n).map (chainMap k A M D c) ≫
      (HomologicalComplex.homologyFunctor _ _ n).map (chainMap k A M E e) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_sub, chainMap_commutator]

/-- The normalized homology operators retain the actual earned bracket rather than a chosen flat connection. -/
theorem normalizedHomologyMap_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) (n : ℕ) :
    normalizedHomologyMap k A M E e n ≫ normalizedHomologyMap k A M D c n -
      normalizedHomologyMap k A M D c n ≫ normalizedHomologyMap k A M E e n =
        normalizedHomologyMap k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) n := by
  change (HomologicalComplex.homologyFunctor _ _ n).map (normalizedChainMap k A M E e) ≫
      (HomologicalComplex.homologyFunctor _ _ n).map (normalizedChainMap k A M D c) -
    (HomologicalComplex.homologyFunctor _ _ n).map (normalizedChainMap k A M D c) ≫
      (HomologicalComplex.homologyFunctor _ _ n).map (normalizedChainMap k A M E e) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_sub, normalizedChainMap_commutator]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

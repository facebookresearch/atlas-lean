/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieBracket

/-!
# Curvature as an actual coefficient chain endomorphism

An A-linear coefficient endomorphism is a connection along the zero
derivation, so the earned coefficient Lie constructor supplies its
raw and normalized chain maps. Curvature is such an A-linear map.
The discrepancy between a Lie commutator and a chosen bracket
connection is therefore its actual coefficient-chain action, with
no flatness or prescribed bracket equation as an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- An actual A-linear coefficient endomorphism is a connection along the zero derivation. -/
def zeroConnection (t : M →ₗ[A] M) : CoefficientConnection k A M (0 : Derivation k A A) where
  map := t.restrictScalars k
  leibniz a m := by simp only [LinearMap.restrictScalars_apply, map_smul, zero_apply, zero_smul, zero_add]

/-- The actual raw coefficient endomorphism chain map, earned through the zero-connection case. -/
def endChainMap (t : M →ₗ[A] M) : Symmetric.chainComplex k A M ⟶ Symmetric.chainComplex k A M :=
  chainMap k A M 0 (zeroConnection k A M t)

/-- Its actual component acts only on the coefficient head. -/
theorem endChainMap_f (t : M →ₗ[A] M) (n : ℕ) :
    (endChainMap k A M t).f n = ModuleCat.ofHom (TensorProduct.map (t.restrictScalars k) LinearMap.id) := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have hzero (i : Fin n) : PiTensorProduct.tprod k (Function.update a i 0) = 0 :=
    (PiTensorProduct.tprod k).map_coord_zero i (by simp)
  simp only [endChainMap, chainMap_f, coefficientLie_tprod, zeroConnection,
    LinearMap.restrictScalars_apply, zero_apply, hzero, TensorProduct.tmul_zero,
    Finset.sum_const_zero, add_zero, ModuleCat.hom_ofHom, TensorProduct.map_tmul,
    LinearMap.id_apply]

/-- The corresponding coefficient endomorphism of the actual normalized complex. -/
def normalizedEndChainMap (t : M →ₗ[A] M) :
    Symmetric.normalizedChainComplex k A M ⟶ Symmetric.normalizedChainComplex k A M :=
  normalizedChainMap k A M 0 (zeroConnection k A M t)

/-- The raw and normalized coefficient endomorphism chain maps have their native projection square. -/
@[reassoc]
theorem normalization_endChainMap (t : M →ₗ[A] M) :
    Symmetric.normalizationProjection k A M ≫ normalizedEndChainMap k A M t =
      endChainMap k A M t ≫ Symmetric.normalizationProjection k A M :=
  normalization_chainMap k A M 0 (zeroConnection k A M t)

/-- The difference between two same-derivation Lie operators is precisely their A-linear coefficient difference. -/
theorem operator_difference (D : Derivation k A A) (c e : CoefficientConnection k A M D) (n : ℕ) :
    coefficientLie k A M D c n - coefficientLie k A M D e n =
      (endChainMap k A M (CoefficientConnection.difference k A M D c e)).f n := by
  rw [endChainMap_f]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m a
  change (c.map m ⊗ₜ[k] a + m ⊗ₜ[k] TensorDerivation.sum D.toLinearMap n a) -
      (e.map m ⊗ₜ[k] a + m ⊗ₜ[k] TensorDerivation.sum D.toLinearMap n a) =
        (c.map m - e.map m) ⊗ₜ[k] a
  rw [TensorProduct.sub_tmul]
  abel

/-- The same actual difference equation holds for the normalized Lie chain maps. -/
theorem normalized_operator_difference (D : Derivation k A A)
    (c e : CoefficientConnection k A M D) (n : ℕ) :
    coefficientNormalizedLie k A M D c n - coefficientNormalizedLie k A M D e n =
      (normalizedEndChainMap k A M (CoefficientConnection.difference k A M D c e)).f n := by
  apply (cancel_epi (Coefficients.normalization k A M n)).1
  rw [comp_sub, normalization, normalization]
  have hnorm := congrArg (fun f => f.f n)
    (normalization_endChainMap k A M (CoefficientConnection.difference k A M D c e))
  change Coefficients.normalization k A M n ≫
      (normalizedEndChainMap k A M (CoefficientConnection.difference k A M D c e)).f n =
    (endChainMap k A M (CoefficientConnection.difference k A M D c e)).f n ≫
      Coefficients.normalization k A M n at hnorm
  rw [hnorm]
  have h := congrArg (fun f => f ≫ Coefficients.normalization k A M n)
    (operator_difference k A M D c e n)
  simpa only [sub_comp] using h

/-- Curvature's actual chain action is the discrepancy from a specified bracket connection. -/
theorem curvature_chainMap (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    chainMap k A M E e ≫ chainMap k A M D c - chainMap k A M D c ≫ chainMap k A M E e -
      chainMap k A M ⁅D, E⁆ r =
        endChainMap k A M (CoefficientConnection.curvature k A M D E c e r) := by
  rw [chainMap_commutator]
  apply HomologicalComplex.hom_ext
  intro n
  exact operator_difference k A M ⁅D, E⁆ (CoefficientConnection.bracket k A M D E c e) r n

/-- The normalized curvature action is the same discrepancy on the actual normalized chain complex. -/
theorem curvature_normalizedChainMap (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    normalizedChainMap k A M E e ≫ normalizedChainMap k A M D c -
      normalizedChainMap k A M D c ≫ normalizedChainMap k A M E e -
        normalizedChainMap k A M ⁅D, E⁆ r =
          normalizedEndChainMap k A M (CoefficientConnection.curvature k A M D E c e r) := by
  rw [normalizedChainMap_commutator]
  apply HomologicalComplex.hom_ext
  intro n
  exact normalized_operator_difference k A M ⁅D, E⁆
    (CoefficientConnection.bracket k A M D E c e) r n

/-- The actual coefficient-endomorphism map on raw Hochschild homology. -/
def endHomologyMap (t : M →ₗ[A] M) (n : ℕ) :
    (Symmetric.chainComplex k A M).homology n ⟶ (Symmetric.chainComplex k A M).homology n :=
  HomologicalComplex.homologyMap (endChainMap k A M t) n

/-- The actual coefficient-endomorphism map on normalized Hochschild homology. -/
def normalizedEndHomologyMap (t : M →ₗ[A] M) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A M).homology n ⟶
      (Symmetric.normalizedChainComplex k A M).homology n :=
  HomologicalComplex.homologyMap (normalizedEndChainMap k A M t) n

/-- Normalization preserves the actual coefficient-endomorphism action on homology. -/
@[reassoc]
theorem normalization_endHomologyMap (t : M →ₗ[A] M) (n : ℕ) :
    HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) n ≫
        normalizedEndHomologyMap k A M t n =
      endHomologyMap k A M t n ≫
        HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) n := by
  rw [normalizedEndHomologyMap, endHomologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, normalization_endChainMap]

/-- The actual curvature endomorphism is the discrepancy from the chosen bracket action on raw homology. -/
theorem curvature_homologyMap (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (n : ℕ) :
    homologyMap k A M E e n ≫ homologyMap k A M D c n -
      homologyMap k A M D c n ≫ homologyMap k A M E e n - homologyMap k A M ⁅D, E⁆ r n =
        endHomologyMap k A M (CoefficientConnection.curvature k A M D E c e r) n := by
  have h := congrArg ((HomologicalComplex.homologyFunctor _ _ n).map)
    (curvature_chainMap k A M D E c e r)
  simpa only [Functor.map_sub, Functor.map_comp, homologyMap, endHomologyMap] using h

/-- The normalized homology action has the same actual curvature discrepancy. -/
theorem curvature_normalizedHomologyMap (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (n : ℕ) :
    normalizedHomologyMap k A M E e n ≫ normalizedHomologyMap k A M D c n -
      normalizedHomologyMap k A M D c n ≫ normalizedHomologyMap k A M E e n -
        normalizedHomologyMap k A M ⁅D, E⁆ r n =
          normalizedEndHomologyMap k A M (CoefficientConnection.curvature k A M D E c e r) n := by
  have h := congrArg ((HomologicalComplex.homologyFunctor _ _ n).map)
    (curvature_normalizedChainMap k A M D E c e r)
  simpa only [Functor.map_sub, Functor.map_comp, normalizedHomologyMap, normalizedEndHomologyMap] using h

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

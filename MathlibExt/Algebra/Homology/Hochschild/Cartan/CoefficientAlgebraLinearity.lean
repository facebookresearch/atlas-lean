/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientNormalization

/-!
# Coefficient-head algebra linearity of contraction

The derivation acts on the last algebra factor, while A acts on
the retained coefficient head. Commutativity of A makes these
actions commute. Thus contraction is A-linear through M in every
degree, although D itself is only k-linear. The native A-linear
normalization quotient transfers this fact to normalized chains.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.Coefficients

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local notation "K" => Symmetric.chainComplex k A M
local notation "N" => Symmetric.normalizedChainComplex k A M

/-- The actual contraction commutes with the algebra action on the retained coefficient. -/
theorem contraction_algebra_smul (D : Derivation k A A) (n : ℕ) (a : A) (x : K.X (n + 1)) :
    (contraction k A M D n).hom (a • x) = a • (contraction k A M D n).hom x := by
  have h : (contraction k A M D n).hom.comp (LinearMap.lsmul k (K.X (n + 1)) a) =
      (LinearMap.lsmul k (K.X n) a).comp (contraction k A M D n).hom := by
    apply ModuleCat.Algebra.Hochschild.tensorPower_ext
    intro m b
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply]
    rw [← TensorProduct.smul_tmul', contraction_tprod, contraction_tprod]
    rw [smul_comm (D (b (Fin.last n))) a m, TensorProduct.smul_tmul',
      smul_comm ((-1 : k) ^ (n + 2)) a]
  exact DFunLike.congr_fun h x

/-- The actual contraction as an A-linear map on the coefficient tensor modules. -/
def algebraContraction (D : Derivation k A A) (n : ℕ) :
    M ⊗[k] TensorPower k (n + 1) A →ₗ[A] M ⊗[k] TensorPower k n A where
  toFun := (contraction k A M D n).hom
  map_add' := (contraction k A M D n).hom.map_add
  map_smul' := contraction_algebra_smul k A M D n

/-- Restriction to k recovers the actual contraction rather than a replacement operator. -/
theorem algebraContraction_restrictScalars (D : Derivation k A A) (n : ℕ) :
    (algebraContraction k A M D n).restrictScalars k = (contraction k A M D n).hom :=
  LinearMap.ext (fun _ => rfl)

/-- The actual normalization map commutes with A acting on its coefficient head. -/
theorem normalization_algebra_smul (n : ℕ) (a : A) (x : K.X n) :
    (normalization k A M n).hom (a • x) = a • (normalization k A M n).hom x := by
  rw [normalization, Symmetric.nativeNormalizationProjection_f]
  exact (Symmetric.algebraNormalizationLevelMap k A M n).map_smul a x

/-- The actual descended contraction is A-linear through its retained coefficient. -/
theorem normalizedContraction_algebra_smul (D : Derivation k A A) (n : ℕ)
    (a : A) (x : N.X (n + 1)) :
    (normalizedContraction k A M D n).hom (a • x) =
      a • (normalizedContraction k A M D n).hom x := by
  obtain ⟨y, hy⟩ := Symmetric.algebraNormalizationLevelMap_surjective k A M (n + 1) x
  have hqy : (normalization k A M (n + 1)).hom y = x := by
    rw [normalization, Symmetric.nativeNormalizationProjection_f]
    exact hy
  rw [← hqy]
  have hp (z : K.X (n + 1)) :
      (normalizedContraction k A M D n).hom ((normalization k A M (n + 1)).hom z) =
        (normalization k A M n).hom ((contraction k A M D n).hom z) :=
    ConcreteCategory.congr_hom (normalization_contraction k A M D n) z
  calc
    _ = (normalizedContraction k A M D n).hom
        ((normalization k A M (n + 1)).hom (a • y)) :=
      congrArg (normalizedContraction k A M D n).hom
        (normalization_algebra_smul k A M (n + 1) a y).symm
    _ = (normalization k A M n).hom ((contraction k A M D n).hom (a • y)) := hp _
    _ = (normalization k A M n).hom (a • (contraction k A M D n).hom y) := by
      rw [contraction_algebra_smul]
    _ = a • (normalization k A M n).hom ((contraction k A M D n).hom y) :=
      normalization_algebra_smul k A M n a _
    _ = _ := congrArg (fun z => a • z) (hp y).symm

/-- The actual normalized coefficient contraction as an A-linear map. -/
def algebraNormalizedContraction (D : Derivation k A A) (n : ℕ) :
    M ⊗[k] TensorPower k (n + 1) (ModuleCat.Algebra.Hochschild.quotientCarrier k A) →ₗ[A]
      M ⊗[k] TensorPower k n (ModuleCat.Algebra.Hochschild.quotientCarrier k A) where
  toFun := (normalizedContraction k A M D n).hom
  map_add' := (normalizedContraction k A M D n).hom.map_add
  map_smul' := normalizedContraction_algebra_smul k A M D n

/-- Restricting the actual normalized A-linear map recovers the canonical quotient contraction. -/
theorem algebraNormalizedContraction_restrictScalars (D : Derivation k A A) (n : ℕ) :
    (algebraNormalizedContraction k A M D n).restrictScalars k =
      (normalizedContraction k A M D n).hom :=
  LinearMap.ext (fun _ => rfl)

/-- The actual A-linear normalization maps intertwine the raw and normalized A-linear contractions. -/
theorem algebraNormalization_contraction (D : Derivation k A A) (n : ℕ) :
    (algebraNormalizedContraction k A M D n).comp
        (Symmetric.algebraNormalizationLevelMap k A M (n + 1)) =
      (Symmetric.algebraNormalizationLevelMap k A M n).comp (algebraContraction k A M D n) := by
  apply LinearMap.ext
  intro x
  exact ConcreteCategory.congr_hom (normalization_contraction k A M D n) x

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientCartanHomology

/-!
# Algebra and coefficient naturality of actual coefficient Lie maps

Intertwining derivations and connections preserve the coefficient
Lie operators on the original tensor terms. The existing factorwise
normalization square transfers that equation to quotient tensors.
When the coefficient map also respects the algebra actions, these
are naturality squares of the actual native coefficient chain maps
and their homology maps. Independent linear-map carrier heights and
the native common-height categorical interface remain explicit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

section IndependentHeights

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- Actual algebra/coefficient maps intertwine the Lie operator when they intertwine D and the coefficient connection. -/
theorem operator_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) (n : ℕ) :
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n).comp
        (coefficientLie k A M DA cA n).hom =
      (coefficientLie k B N DB cB n).hom.comp
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, coefficientLie_tprod, map_add, map_sum,
    ModuleCat.Algebra.Hochschild.linearMap_tprod, hc]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj, hD]

/-- The actual normalized tensor map preserves the coefficient Lie operator through its native projection square. -/
theorem normalized_operator_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) (n : ℕ) :
    (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n).comp
        (coefficientNormalizedLie k A M DA cA n).hom =
      (coefficientNormalizedLie k B N DB cB n).hom.comp
        (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n) := by
  apply TensorPower.coefficientQuotientMap_cancel
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A) M n
  rw [← Coefficients.normalization_hom]
  have hA := congrArg ModuleCat.Hom.hom (normalization k A M DA cA n)
  have hB := congrArg ModuleCat.Hom.hom (normalization k B N DB cB n)
  change (coefficientNormalizedLie k A M DA cA n).hom.comp (Coefficients.normalization k A M n).hom =
    (Coefficients.normalization k A M n).hom.comp (coefficientLie k A M DA cA n).hom at hA
  change (coefficientNormalizedLie k B N DB cB n).hom.comp (Coefficients.normalization k B N n).hom =
    (Coefficients.normalization k B N n).hom.comp (coefficientLie k B N DB cB n).hom at hB
  calc
    _ = (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n).comp
        ((Coefficients.normalization k A M n).hom.comp (coefficientLie k A M DA cA n).hom) := by
      rw [LinearMap.comp_assoc, hA]
    _ = (Coefficients.normalization k B N n).hom.comp
        ((ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n).comp
          (coefficientLie k A M DA cA n).hom) := by
      rw [← LinearMap.comp_assoc, Coefficients.normalization_linearMap, LinearMap.comp_assoc]
    _ = (Coefficients.normalization k B N n).hom.comp
        ((coefficientLie k B N DB cB n).hom.comp
          (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n)) := by
      rw [operator_naturality g f DA DB cA cB hD hc n]
    _ = (coefficientNormalizedLie k B N DB cB n).hom.comp
        ((ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n).comp
          (Coefficients.normalization k A M n).hom) := by
      rw [Coefficients.normalization_linearMap, ← LinearMap.comp_assoc, hB, LinearMap.comp_assoc]
    _ = _ := (LinearMap.comp_assoc _ _ _).symm

end IndependentHeights

section CommonCoefficientHeight

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M N : Type (max u v v' z)} [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module A M] [Module B N]
  [SMulCommClass k A M] [SMulCommClass k B N]
  [IsScalarTower k A M] [IsScalarTower k B N]

/-- The actual native raw coefficient chain map intertwines the earned coefficient Lie chain maps. -/
@[reassoc]
theorem chainMap_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) :
    chainMap k A M DA cA ≫ Symmetric.coefficientChainMap.{u, v, v', z} g f hf =
      Symmetric.coefficientChainMap.{u, v, v', z} g f hf ≫ chainMap k B N DB cB := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  simpa only [HomologicalComplex.comp_f, chainMap_f, Symmetric.coefficientChainMap_f,
    ModuleCat.hom_comp, ModuleCat.hom_ofHom] using operator_naturality g f DA DB cA cB hD hc n

/-- The actual normalized coefficient chain map intertwines the normalized Lie chain maps. -/
@[reassoc]
theorem normalizedChainMap_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) :
    normalizedChainMap k A M DA cA ≫ Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf =
      Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf ≫ normalizedChainMap k B N DB cB := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  simpa only [HomologicalComplex.comp_f, normalizedChainMap_f, Symmetric.normalizedCoefficientMap_f,
    ModuleCat.hom_comp, ModuleCat.hom_ofHom] using normalized_operator_naturality g f DA DB cA cB hD hc n

/-- Native raw homology maps preserve the coupled algebra/coefficient Lie naturality square. -/
@[reassoc]
theorem homologyMap_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) (n : ℕ) :
    homologyMap k A M DA cA n ≫
        HomologicalComplex.homologyMap (Symmetric.coefficientChainMap.{u, v, v', z} g f hf) n =
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMap.{u, v, v', z} g f hf) n ≫
        homologyMap k B N DB cB n := by
  rw [homologyMap, homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, chainMap_naturality g f hf DA DB cA cB hD hc]

/-- The actual normalized homology maps have the same coupled naturality equation. -/
@[reassoc]
theorem normalizedHomologyMap_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (cA : CoefficientConnection k A M DA) (cB : CoefficientConnection k B N DB)
    (hD : ∀ a, g (DA a) = DB (g a)) (hc : ∀ m, f (cA.map m) = cB.map (f m)) (n : ℕ) :
    normalizedHomologyMap k A M DA cA n ≫
        HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf) n =
      HomologicalComplex.homologyMap (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf) n ≫
        normalizedHomologyMap k B N DB cB n := by
  rw [normalizedHomologyMap, normalizedHomologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, normalizedChainMap_naturality g f hf DA DB cA cB hD hc]

end CommonCoefficientHeight

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

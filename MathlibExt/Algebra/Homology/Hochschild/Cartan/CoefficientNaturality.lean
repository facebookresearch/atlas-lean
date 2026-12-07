/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientNormalization
public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationNaturality

/-!
# Naturality of coefficient contraction

An algebra map intertwining derivations and a compatible coefficient
map preserve the actual signed last-factor contraction. This is
proved on native coefficient tensor words with independent carrier
universes. The native normalization square gives the same result
on quotient tensors. At the canonical common coefficient height,
the equations are the component squares of the existing raw and
normalized coefficient chain maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v v' w w' z

namespace ModuleCat.Algebra.Hochschild.Cartan.Coefficients

section IndependentHeights

variable {k : Type u} [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type v'} [CommRing B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module B N]
  [SMulCommClass k B N] [IsScalarTower k B N]

/-- Native coefficient tensor maps preserve contraction under the actual derivation/action compatibilities. -/
theorem contraction_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, g (DA a) = DB (g a)) (n : ℕ) :
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n).comp
        (contraction k A M DA n).hom =
      (contraction k B N DB n).hom.comp
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (n + 1)) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simpa only [LinearMap.comp_apply, contraction_tprod,
    ModuleCat.Algebra.Hochschild.linearMap_tprod, map_smul, hf, hD]

/-- The actual native coefficient-map normalization square on independent-universe linear maps. -/
theorem normalization_linearMap (g : A →ₐ[k] B) (f : M →ₗ[k] N) (n : ℕ) :
    (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n).comp
        (normalization k A M n).hom =
      (normalization k B N n).hom.comp
        (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n) := by
  rw [normalization_hom, normalization_hom]
  exact ModuleCat.Algebra.Hochschild.normalizationLevelMap_naturality g.toLinearMap f g.map_one n

/-- The actual quotient-tensor coefficient map preserves normalized contraction. -/
theorem normalizedContraction_naturality (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, g (DA a) = DB (g a)) (n : ℕ) :
    (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n).comp
        (normalizedContraction k A M DA n).hom =
      (normalizedContraction k B N DB n).hom.comp
        (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one (n + 1)) := by
  apply TensorPower.coefficientQuotientMap_cancel
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A) M (n + 1)
  rw [← normalization_hom]
  have hA := congrArg ModuleCat.Hom.hom (normalization_contraction k A M DA n)
  have hB := congrArg ModuleCat.Hom.hom (normalization_contraction k B N DB n)
  change (normalizedContraction k A M DA n).hom.comp (normalization k A M (n + 1)).hom =
    (normalization k A M n).hom.comp (contraction k A M DA n).hom at hA
  change (normalizedContraction k B N DB n).hom.comp (normalization k B N (n + 1)).hom =
    (normalization k B N n).hom.comp (contraction k B N DB n).hom at hB
  calc
    _ = (ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one n).comp
        ((normalization k A M n).hom.comp (contraction k A M DA n).hom) := by
      rw [LinearMap.comp_assoc, hA]
    _ = (normalization k B N n).hom.comp
        ((ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n).comp
          (contraction k A M DA n).hom) := by
      rw [← LinearMap.comp_assoc, normalization_linearMap, LinearMap.comp_assoc]
    _ = (normalization k B N n).hom.comp
        ((contraction k B N DB n).hom.comp
          (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f (n + 1))) := by
      rw [contraction_naturality g f hf DA DB hD n]
    _ = (normalizedContraction k B N DB n).hom.comp
        ((ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap g.toLinearMap f g.map_one (n + 1)).comp
          (normalization k A M (n + 1)).hom) := by
      rw [normalization_linearMap, ← LinearMap.comp_assoc, hB, LinearMap.comp_assoc]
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

/-- The actual raw coefficient chain map has the contraction component square. -/
@[reassoc]
theorem coefficientChainMap_contraction (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, g (DA a) = DB (g a)) (n : ℕ) :
    (Symmetric.coefficientChainMap.{u, v, v', z} g f hf).f (n + 1) ≫
        contraction k B N DB n =
      contraction k A M DA n ≫ (Symmetric.coefficientChainMap.{u, v, v', z} g f hf).f n := by
  apply ModuleCat.hom_ext
  simpa only [Symmetric.coefficientChainMap_f, ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
    (contraction_naturality g f hf DA DB hD n).symm

/-- The actual normalized coefficient chain map has the corresponding quotient contraction square. -/
@[reassoc]
theorem normalizedCoefficientMap_contraction (g : A →ₐ[k] B) (f : M →ₗ[k] N)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, g (DA a) = DB (g a)) (n : ℕ) :
    (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf).f (n + 1) ≫
        normalizedContraction k B N DB n =
      normalizedContraction k A M DA n ≫
        (Symmetric.normalizedCoefficientMap.{u, v, v', z} g f hf).f n := by
  apply ModuleCat.hom_ext
  simpa only [Symmetric.normalizedCoefficientMap_f, ModuleCat.hom_comp, ModuleCat.hom_ofHom] using
    (normalizedContraction_naturality g f hf DA DB hD n).symm

end CommonCoefficientHeight

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.FullNormalization
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedContraction

/-!
# Naturality of the general higher Cartan homotopy

Intertwining algebra derivations preserve each finite cyclic/head
transgression term and native front-unit insertion. The normalized
higher operator is then natural through the existing factorwise
normalization map and its genuine surjectivity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.HigherNaturality

variable (k : Type u) [CommRing k]
  {A : Type v} [CommRing A] [Algebra k A]
  {B : Type w} [CommRing B] [Algebra k B]

/-- The actual regular tensor map intertwines every native signed residue action. -/
theorem cyclicPower (f : A →ₐ[k] B) (n : ℕ) (j : ℤ) :
    (TensorPower.consLevelMap f.toLinearMap n).comp (NonUnital.cyclicPowerMap k A n j).hom =
      (NonUnital.cyclicPowerMap k B n j).hom.comp (TensorPower.consLevelMap f.toLinearMap n) := by
  apply LinearMap.ext
  intro x
  exact TensorPower.consCyclicRepresentation_natural f.toLinearMap n
    (Multiplicative.ofAdd (j : ZMod (n + 1))) x

/-- Intertwining derivations give naturality of each actual triangular transgression term. -/
theorem transgressionTerm (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) (z : HomotopyTriangle n) :
    (TensorPower.consLevelMap f.toLinearMap n).comp (Cartan.transgressionTerm k A DA n z).hom =
      (Cartan.transgressionTerm k B DB n z).hom.comp (TensorPower.consLevelMap f.toLinearMap n) := by
  simp only [Cartan.transgressionTerm, ModuleCat.hom_comp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc, cyclicPower, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, headDerivative_naturality k f DA DB hD,
    LinearMap.comp_assoc, cyclicPower]
  rfl

/-- The full finite transgression is natural under the actual intertwining algebra map. -/
theorem transgression (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (TensorPower.consLevelMap f.toLinearMap n).comp (Cartan.transgression k A DA n).hom =
      (Cartan.transgression k B DB n).hom.comp (TensorPower.consLevelMap f.toLinearMap n) := by
  simp only [Cartan.transgression, ModuleCat.hom_sum, LinearMap.comp_sum, LinearMap.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  exact transgressionTerm k f DA DB hD n z

/-- The general raw higher homotopy uses the natural native front-unit insertion. -/
theorem higherHomotopy (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (TensorPower.consLevelMap f.toLinearMap (n + 1)).comp (Cartan.higherHomotopy k A DA n).hom =
      (Cartan.higherHomotopy k B DB n).hom.comp (TensorPower.consLevelMap f.toLinearMap n) := by
  simp only [Cartan.higherHomotopy, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_assoc]
  have hs := NonUnital.extraDegeneracyWith_naturality f.toLinearMap (1 : A) n
  simp only [map_one] at hs
  rw [← LinearMap.comp_assoc, hs, LinearMap.comp_assoc, transgression k f DA DB hD n]

/-- The existing normalized regular tensor map, in independent carrier universes. -/
def normalizedMap (f : A →ₐ[k] B) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).X n →ₗ[k]
      (Symmetric.normalizedChainComplex k B B).X n :=
  ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap f.toLinearMap f.toLinearMap f.map_one n

/-- The chosen normalized tensor map is the actual factorwise normalization of the raw map. -/
theorem normalizedMap_projection (f : A →ₐ[k] B) (n : ℕ) :
    (normalizedMap k f n).comp (normalization k A n).hom =
      (normalization k B n).hom.comp (TensorPower.consLevelMap f.toLinearMap n) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [LinearMap.comp_apply, normalization_word, normalizedMap,
    ModuleCat.Algebra.Hochschild.normalizedLevelLinearMap_tmul_tprod,
    TensorPower.consLevelMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod]

/-- The general normalized higher Cartan operator is natural for actual intertwining algebra maps. -/
theorem normalizedHigherHomotopy (f : A →ₐ[k] B)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (normalizedMap k f (n + 1)).comp (FullNormalization.normalizedHigherHomotopy k A DA n).hom =
      (FullNormalization.normalizedHigherHomotopy k B DB n).hom.comp (normalizedMap k f n) := by
  apply LinearMap.ext
  intro y
  have hq : Function.Surjective (normalization k A n).hom := by
    rw [normalization, Symmetric.nativeNormalizationProjection_f]
    exact Symmetric.algebraNormalizationLevelMap_surjective k A A n
  obtain ⟨x, rfl⟩ := hq y
  have hA := congrArg ModuleCat.Hom.hom (FullNormalization.normalization_higherHomotopy k A DA n)
  have hB := congrArg ModuleCat.Hom.hom (FullNormalization.normalization_higherHomotopy k B DB n)
  have hraw := higherHomotopy k f DA DB hD n
  have h := congrArg (fun g => g x) (show
      (normalizedMap k f (n + 1)).comp
          ((FullNormalization.normalizedHigherHomotopy k A DA n).hom.comp (normalization k A n).hom) =
        (FullNormalization.normalizedHigherHomotopy k B DB n).hom.comp
          ((normalizedMap k f n).comp (normalization k A n).hom) from by
    rw [hA, normalizedMap_projection, LinearMap.comp_assoc,
      hraw, ← LinearMap.comp_assoc, ← hB, normalizedMap_projection])
  simpa only [LinearMap.comp_apply] using h

/-- The descended contraction is natural under the same actual intertwining algebra map. -/
theorem normalizedContraction (f : A →ₐ[k] B)
    (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (normalizedMap k f n).comp (Cartan.normalizedContraction k A DA n).hom =
      (Cartan.normalizedContraction k B DB n).hom.comp (normalizedMap k f (n + 1)) := by
  apply LinearMap.ext
  intro y
  have hq : Function.Surjective (normalization k A (n + 1)).hom := by
    rw [normalization, Symmetric.nativeNormalizationProjection_f]
    exact Symmetric.algebraNormalizationLevelMap_surjective k A A (n + 1)
  obtain ⟨x, rfl⟩ := hq y
  have hA := congrArg ModuleCat.Hom.hom (Cartan.normalization_contraction k A DA n)
  have hB := congrArg ModuleCat.Hom.hom (Cartan.normalization_contraction k B DB n)
  have hraw := contraction_naturality k f DA DB hD n
  have h := congrArg (fun g => g x) (show
      (normalizedMap k f n).comp
          ((Cartan.normalizedContraction k A DA n).hom.comp (normalization k A (n + 1)).hom) =
        (Cartan.normalizedContraction k B DB n).hom.comp
          ((normalizedMap k f (n + 1)).comp (normalization k A (n + 1)).hom) from by
    rw [hA, normalizedMap_projection, LinearMap.comp_assoc,
      hraw, ← LinearMap.comp_assoc, ← hB, normalizedMap_projection])
  simpa only [LinearMap.comp_apply] using h

end ModuleCat.Algebra.Hochschild.Cartan.HigherNaturality

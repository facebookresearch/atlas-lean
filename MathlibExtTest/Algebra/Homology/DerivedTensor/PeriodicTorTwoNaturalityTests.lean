/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.DerivedTensor.TorModelCoherence
import MathlibExt.Algebra.Homology.DerivedTensor.TorAmplitude
import MathlibExt.Algebra.Homology.DerivedTensor.ScalarPeriodicResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Nonflat periodic Tor₂ and noncommuting coefficient maps

The rank-one periodic complex with differential 2 over ZMod 4 resolves
ZMod 2. Tensoring with two copies of ZMod 2 kills every differential, so
Tor in every degree has the two original coefficient coordinates.

In degree two, the upper coefficient map kills the nonzero first basis
class and sends the second basis class to it. The lower-then-upper route
fixes the first basis class; the upper-then-lower route kills it. These
same classes and routes are constructed in actual degree -2 model homology.
The scalar-periodic equational criterion proves that both coefficient
modules used here are nonflat.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory ModuleCat.DerivedTensor
open ModuleCat.DerivedTensor.KFlatReplacement

namespace MathlibExtTest.DerivedTensor.PeriodicTorTwo

private abbrev R := ZMod 4
private abbrev C := ModuleCat.{0} R

private def reduction : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private instance coefficientModule : Module R (ZMod 2) :=
  Module.compHom (ZMod 2) reduction

private abbrev M : C := ModuleCat.of R (ZMod 2)
private abbrev V : C := ModuleCat.of R (ZMod 2 × ZMod 2)
private abbrev F : C ⥤ C ⥤ C := curriedTensor C

private def reductionLinearMap : R →ₗ[R] ZMod 2 where
  toFun := reduction
  map_add' := map_add reduction
  map_smul' a x := by
    change reduction (a * x) = reduction a * reduction x
    exact map_mul reduction a x

private def augmentation : ModuleCat.of R R ⟶ M := ModuleCat.ofHom reductionLinearMap

private lemma two_square_zero : (2 : R) * 2 = 0 := by decide

private lemma reduction_two : reduction (2 : R) = 0 := by decide

private lemma augmentation_zero : scalarPeriodicMap (2 : R) ≫ augmentation = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction (2 * x) = 0
  rw [map_mul, reduction_two, zero_mul]

private lemma augmentation_surjective : Function.Surjective augmentation.hom :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

private lemma augmentation_exact (x : R) (hx : augmentation.hom x = 0) :
    ∃ y : R, 2 * y = x := by
  change reduction x = 0 at hx
  fin_cases x
  · exact ⟨0, by decide⟩
  · exact False.elim ((by decide : reduction (1 : R) ≠ 0) hx)
  · exact ⟨1, by decide⟩
  · exact False.elim ((by decide : reduction (3 : R) ≠ 0) hx)

private lemma scalar_exact (x : R) (hx : 2 * x = 0) : ∃ y : R, 2 * y = x := by
  fin_cases x
  · exact ⟨0, by decide⟩
  · exact False.elim ((by decide : (2 : R) * 1 ≠ 0) hx)
  · exact ⟨1, by decide⟩
  · exact False.elim ((by decide : (2 : R) * 3 ≠ 0) hx)

private def periodicResolution : ProjectiveResolution M :=
  scalarPeriodicResolution (2 : R) two_square_zero augmentation augmentation_zero
    augmentation_surjective augmentation_exact scalar_exact

private lemma two_coefficient_zero (x : M) : (2 : R) • x = 0 := by
  change reduction (2 : R) * x = 0
  rw [reduction_two, zero_mul]

private lemma two_vector_zero (x : V) : (2 : R) • x = 0 := by
  apply Prod.ext
  · exact two_coefficient_zero x.1
  · exact two_coefficient_zero x.2

private lemma coefficient_not_flat : ¬ Module.Flat R M :=
  not_flat_of_scalar_periodic (2 : R) scalar_exact M two_coefficient_zero

private lemma vector_not_flat : ¬ Module.Flat R V :=
  not_flat_of_scalar_periodic (2 : R) scalar_exact V two_vector_zero

private def torIso (n : ℕ) : ((F.leftDerivedBifunctor n).obj M).obj V ≅ V :=
  scalarPeriodicTorIso (2 : R) two_square_zero augmentation augmentation_zero
    augmentation_surjective augmentation_exact scalar_exact V two_vector_zero n

private lemma torIso_naturality (g : V ⟶ V) (n : ℕ) :
    ((F.leftDerivedBifunctor n).obj M).map g ≫ (torIso n).hom = (torIso n).hom ≫ g :=
  scalarPeriodicTorIso_naturality (2 : R) two_square_zero augmentation augmentation_zero
    augmentation_surjective augmentation_exact scalar_exact two_vector_zero two_vector_zero g n

private def e₁ : V := (1, 0)
private def e₂ : V := (0, 1)

private lemma e₁_ne_zero : e₁ ≠ 0 := by decide

private def upper : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (x.2, 0)
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a x; ext <;> simp }

private def lower : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => (0, x.1)
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a x; ext <;> simp }

private lemma upper_e₁ : upper.hom e₁ = 0 := rfl
private lemma upper_e₂ : upper.hom e₂ = e₁ := rfl
private lemma lower_e₁ : lower.hom e₁ = e₂ := rfl
private lemma lower_e₂ : lower.hom e₂ = 0 := rfl

private def torClass (n : ℕ) (x : V) : ((F.leftDerivedBifunctor n).obj M).obj V :=
  (torIso n).inv.hom x

private lemma torIso_torClass (n : ℕ) (x : V) : (torIso n).hom.hom (torClass n x) = x :=
  ModuleCat.hom_inv_apply (torIso n) x

private lemma torClass_zero (n : ℕ) : torClass n (0 : V) = 0 :=
  (torIso n).inv.hom.map_zero

private lemma torClass_ne_zero (n : ℕ) : torClass n e₁ ≠ 0 := by
  intro h
  have hx := congrArg (torIso n).hom.hom h
  rw [torIso_torClass, map_zero] at hx
  exact e₁_ne_zero hx

private lemma tor_map_class (g : V ⟶ V) (n : ℕ) (x : V) :
    (((F.leftDerivedBifunctor n).obj M).map g).hom (torClass n x) =
      torClass n (g.hom x) := by
  have hi : Function.Injective (torIso n).hom.hom :=
    (ModuleCat.mono_iff_injective (torIso n).hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom (torIso_naturality g n) (torClass n x)
  change (torIso n).hom.hom
      ((((F.leftDerivedBifunctor n).obj M).map g).hom (torClass n x)) =
    g.hom ((torIso n).hom.hom (torClass n x)) at h
  rw [torIso_torClass] at h
  exact h.trans (torIso_torClass n (g.hom x)).symm

private lemma tor_upper_kills_first :
    (((F.leftDerivedBifunctor 2).obj M).map upper).hom (torClass 2 e₁) = 0 := by
  rw [tor_map_class, upper_e₁, torClass_zero]

private lemma tor_upper_second :
    (((F.leftDerivedBifunctor 2).obj M).map upper).hom (torClass 2 e₂) = torClass 2 e₁ := by
  rw [tor_map_class, upper_e₂]

private lemma tor_upper_lower_first :
    (((F.leftDerivedBifunctor 2).obj M).map (upper ≫ lower)).hom (torClass 2 e₁) = 0 := by
  rw [tor_map_class]
  change torClass 2 (lower.hom (upper.hom e₁)) = 0
  rw [upper_e₁, map_zero, torClass_zero]

private lemma tor_lower_upper_first :
    (((F.leftDerivedBifunctor 2).obj M).map (lower ≫ upper)).hom (torClass 2 e₁) =
      torClass 2 e₁ := by
  rw [tor_map_class]
  change torClass 2 (upper.hom (lower.hom e₁)) = torClass 2 e₁
  rw [lower_e₁, upper_e₂]

private lemma tor_routes_distinct :
    ((F.leftDerivedBifunctor 2).obj M).map (upper ≫ lower) ≠
      ((F.leftDerivedBifunctor 2).obj M).map (lower ≫ upper) := by
  intro h
  have hx := ConcreteCategory.congr_hom h (torClass 2 e₁)
  rw [tor_upper_lower_first, tor_lower_upper_first] at hx
  exact torClass_ne_zero 2 hx.symm

example : ¬ Module.Flat R M ∧ ¬ Module.Flat R V := ⟨coefficient_not_flat, vector_not_flat⟩

example : periodicResolution.complex.X 2 = ModuleCat.of R R := rfl

example : periodicResolution.complex.d 3 2 = scalarPeriodicMap (2 : R) :=
  scalarPeriodicComplex_d (2 : R) two_square_zero 2

example : ((F.leftDerivedBifunctor 2).obj M).obj V ≅ V := torIso 2

example : torClass 2 e₁ ≠ 0 ∧ (torIso 2).hom.hom (torClass 2 e₁) = (1, 0) :=
  ⟨torClass_ne_zero 2, torIso_torClass 2 e₁⟩

example : upper.hom e₂ ≠ 0 ∧ upper.hom e₁ = 0 := ⟨e₁_ne_zero, upper_e₁⟩

example : (((F.leftDerivedBifunctor 2).obj M).map upper).hom (torClass 2 e₁) = 0 ∧
    (((F.leftDerivedBifunctor 2).obj M).map upper).hom (torClass 2 e₂) = torClass 2 e₁ :=
  ⟨tor_upper_kills_first, tor_upper_second⟩

example : ((F.leftDerivedBifunctor 2).obj M).map (upper ≫ lower) ≠
    ((F.leftDerivedBifunctor 2).obj M).map (lower ≫ upper) := tor_routes_distinct

section Model

variable [HasDerivedCategory C]

private def modelIso (P : KFlatReplacement R) (n : ℕ) :
    ((P.tensorHomology (-(n : ℤ))).obj M).obj V ≅ V :=
  (P.projectiveResolutionTorNatIso periodicResolution n).app V ≪≫ torIso n

private def modelClass (P : KFlatReplacement R) (n : ℕ) (x : V) :
    ((P.tensorHomology (-(n : ℤ))).obj M).obj V := (modelIso P n).inv.hom x

private lemma modelIso_modelClass (P : KFlatReplacement R) (n : ℕ) (x : V) :
    (modelIso P n).hom.hom (modelClass P n x) = x :=
  ModuleCat.hom_inv_apply (modelIso P n) x

private lemma modelClass_zero (P : KFlatReplacement R) (n : ℕ) :
    modelClass P n (0 : V) = 0 := (modelIso P n).inv.hom.map_zero

private lemma modelClass_ne_zero (P : KFlatReplacement R) (n : ℕ) :
    modelClass P n e₁ ≠ 0 := by
  intro h
  have hx := congrArg (modelIso P n).hom.hom h
  rw [modelIso_modelClass, map_zero] at hx
  exact e₁_ne_zero hx

private lemma modelIso_naturality (P : KFlatReplacement R) (g : V ⟶ V) (n : ℕ) :
    ((P.tensorHomology (-(n : ℤ))).obj M).map g ≫ (modelIso P n).hom =
      (modelIso P n).hom ≫ g := by
  change _ ≫ ((P.projectiveResolutionTorNatIso periodicResolution n).hom.app V ≫
      (torIso n).hom) =
    ((P.projectiveResolutionTorNatIso periodicResolution n).hom.app V ≫ (torIso n).hom) ≫ g
  rw [← Category.assoc, projectiveResolutionTorNatIso_coefficient_naturality,
    Category.assoc, torIso_naturality, ← Category.assoc]

private lemma model_map_class (P : KFlatReplacement R) (g : V ⟶ V) (n : ℕ) (x : V) :
    (((P.tensorHomology (-(n : ℤ))).obj M).map g).hom (modelClass P n x) =
      modelClass P n (g.hom x) := by
  have hi : Function.Injective (modelIso P n).hom.hom :=
    (ModuleCat.mono_iff_injective (modelIso P n).hom).mp inferInstance
  apply hi
  have h := ConcreteCategory.congr_hom (modelIso_naturality P g n) (modelClass P n x)
  change (modelIso P n).hom.hom
      ((((P.tensorHomology (-(n : ℤ))).obj M).map g).hom (modelClass P n x)) =
    g.hom ((modelIso P n).hom.hom (modelClass P n x)) at h
  rw [modelIso_modelClass] at h
  exact h.trans (modelIso_modelClass P n (g.hom x)).symm

private lemma model_upper_kills_first (P : KFlatReplacement R) :
    (((P.tensorHomology (-2)).obj M).map upper).hom (modelClass P 2 e₁) = 0 := by
  rw [model_map_class, upper_e₁, modelClass_zero]

private lemma model_routes_distinct (P : KFlatReplacement R) :
    ((P.tensorHomology (-2)).obj M).map (upper ≫ lower) ≠
      ((P.tensorHomology (-2)).obj M).map (lower ≫ upper) := by
  intro h
  have hx := ConcreteCategory.congr_hom h (modelClass P 2 e₁)
  rw [model_map_class, model_map_class] at hx
  change modelClass P 2 (lower.hom (upper.hom e₁)) =
    modelClass P 2 (upper.hom (lower.hom e₁)) at hx
  rw [upper_e₁, map_zero, modelClass_zero, lower_e₁, upper_e₂] at hx
  exact modelClass_ne_zero P 2 hx.symm

private lemma model_change_class (P T : KFlatReplacement R) (n : ℕ) (x : V) :
    (((P.modelHomologyComparisonNatIso T (-(n : ℤ))).hom.app M).app V).hom
        (modelClass P n x) = modelClass T n x := by
  have hi : Function.Injective (modelIso T n).hom.hom :=
    (ModuleCat.mono_iff_injective (modelIso T n).hom).mp inferInstance
  apply hi
  have hroute : ((P.modelHomologyComparisonNatIso T (-(n : ℤ))).hom.app M).app V ≫
      (modelIso T n).hom = (modelIso P n).hom := by
    change _ ≫ ((T.projectiveResolutionTorNatIso periodicResolution n).hom.app V ≫
        (torIso n).hom) =
      (P.projectiveResolutionTorNatIso periodicResolution n).hom.app V ≫ (torIso n).hom
    rw [← Category.assoc, modelHomologyComparison_comp_projectiveResolutionTorNatIso]
  have h := ConcreteCategory.congr_hom hroute (modelClass P n x)
  change (modelIso T n).hom.hom
      ((((P.modelHomologyComparisonNatIso T (-(n : ℤ))).hom.app M).app V).hom
        (modelClass P n x)) = (modelIso P n).hom.hom (modelClass P n x) at h
  rw [modelIso_modelClass] at h
  exact h.trans (modelIso_modelClass T n x).symm

example (P : KFlatReplacement R) : ((P.tensorHomology (-2)).obj M).obj V ≅ V := modelIso P 2

example (P : KFlatReplacement R) : modelClass P 2 e₁ ≠ 0 ∧
    (modelIso P 2).hom.hom (modelClass P 2 e₁) = (1, 0) :=
  ⟨modelClass_ne_zero P 2, modelIso_modelClass P 2 e₁⟩

example (P : KFlatReplacement R) :
    (((P.tensorHomology (-2)).obj M).map upper).hom (modelClass P 2 e₁) = 0 :=
  model_upper_kills_first P

example (P : KFlatReplacement R) :
    ((P.tensorHomology (-2)).obj M).map (upper ≫ lower) ≠
      ((P.tensorHomology (-2)).obj M).map (lower ≫ upper) := model_routes_distinct P

example (P T : KFlatReplacement R) :
    (((P.modelHomologyComparisonNatIso T (-2)).hom.app M).app V).hom
      (modelClass P 2 e₁) = modelClass T 2 e₁ := model_change_class P T 2 e₁

example (P : KFlatReplacement R) : IsZero (((P.tensorHomology 1).obj M).obj V) :=
  P.isZero_tensorHomology_of_pos M V 1 (by decide)

example (P : KFlatReplacement R) : ¬ Module.Flat R V ∧
    IsZero (((P.tensorHomology (-1)).obj (ModuleCat.of R R)).obj V) :=
  ⟨vector_not_flat, P.isZero_tensorHomology_projective_succ (ModuleCat.of R R) V 0⟩

end Model

end MathlibExtTest.DerivedTensor.PeriodicTorTwo

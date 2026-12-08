/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.KFlat
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Single

/-!
# A derived tensor model from actual K-flat replacements

A K-flat replacement model consists of a functor on integer cochain complexes, an actual
natural quasi-isomorphism from its value to the original complex, and K-flatness of all its
values. The existence of such a functor is a separate foundational input.

The tensor model below applies that functor to the degree-zero complexes of the two module
arguments, takes the native tensor total complex, and applies the native localization functor
to the derived category. The data structure contains no derived-category comparison isomorphism.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable (R : Type u) [CommRing R]

/-- Actual functorial K-flat replacement data for integer cochain complexes of R-modules.
Every comparison is a supplied cochain map and a quasi-isomorphism, and every replacement
is K-flat for the native tensor total complex. Existence of this data is not asserted here. -/
structure KFlatReplacement where
  replacement : Complex R ⥤ Complex R
  augmentation : replacement ⟶ 𝟭 (Complex R)
  augmentation_quasiIso : ∀ K, QuasiIso (augmentation.app K)
  isKFlat_obj : ∀ K, IsKFlat (replacement.obj K)

variable {R}

namespace KFlatReplacement

variable (P : KFlatReplacement R)

instance augmentation_app_quasiIso (K : Complex R) : QuasiIso (P.augmentation.app K) :=
  P.augmentation_quasiIso K

instance replacement_obj_isKFlat (K : Complex R) : IsKFlat (P.replacement.obj K) :=
  P.isKFlat_obj K

/-- The natural augmentation and two-out-of-three imply that replacement preserves every
quasi-isomorphism, rather than requiring this as an additional field. -/
theorem replacement_map_quasiIso {K L : Complex R} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (P.replacement.map f) := by
  haveI : QuasiIso (P.replacement.map f ≫ P.augmentation.app L) := by
    rw [P.augmentation.naturality f]
    infer_instance
  exact HomologicalComplex.quasiIso_of_comp_right _ _

instance replacement_map_quasiIso_instance {K L : Complex R} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (P.replacement.map f) :=
  P.replacement_map_quasiIso f

/-- The same actual augmentation also reflects quasi-isomorphisms. -/
theorem replacement_map_quasiIso_iff {K L : Complex R} (f : K ⟶ L) :
    QuasiIso (P.replacement.map f) ↔ QuasiIso f := by
  constructor
  · intro hf
    letI : QuasiIso (P.replacement.map f) := hf
    haveI : QuasiIso (P.augmentation.app K ≫ f) := by
      rw [← P.augmentation.naturality f]
      infer_instance
    exact HomologicalComplex.quasiIso_of_comp_left _ _
  · intro hf
    letI : QuasiIso f := hf
    exact P.replacement_map_quasiIso f

/-- A module is viewed as an integer cochain complex concentrated in degree zero. -/
abbrev moduleComplex : ModuleCat.{u} R ⥤ Complex R :=
  HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0

/-- The model's actual K-flat complex assigned to a module in degree zero. -/
abbrev moduleReplacement : ModuleCat.{u} R ⥤ Complex R :=
  moduleComplex (R := R) ⋙ P.replacement

instance moduleReplacement_obj_isKFlat (M : ModuleCat.{u} R) :
    IsKFlat (P.moduleReplacement.obj M) :=
  P.isKFlat_obj ((moduleComplex (R := R)).obj M)

/-- The model's actual quasi-isomorphism from its module replacement
to the module in degree zero. -/
abbrev moduleAugmentation : P.moduleReplacement ⟶ moduleComplex (R := R) :=
  whiskerLeft (moduleComplex (R := R)) P.augmentation

instance moduleAugmentation_app_quasiIso (M : ModuleCat.{u} R) :
    QuasiIso (P.moduleAugmentation.app M) :=
  P.augmentation_quasiIso ((moduleComplex (R := R)).obj M)

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- The derived tensor model on modules: resolve both degree-zero inputs, tensor their
actual integer cochain complexes, and localize. No coefficient flatness is required. -/
def derivedTensorModules : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤
    DerivedCategory (ModuleCat.{u} R) where
  obj M := P.moduleReplacement ⋙
    (curriedTensor (Complex R)).obj (P.moduleReplacement.obj M) ⋙ DerivedCategory.Q
  map f := whiskerRight
    (whiskerLeft P.moduleReplacement
      ((curriedTensor (Complex R)).map (P.moduleReplacement.map f))) DerivedCategory.Q
  map_id M := by
    ext N
    simp
  map_comp f g := by
    ext N
    simp [Functor.map_comp]

/-- The tensor model's value is the native derived-category image of the tensor total complex. -/
theorem derivedTensorModules_obj (M N : ModuleCat.{u} R) :
    (P.derivedTensorModules.obj M).obj N =
      DerivedCategory.Q.obj (P.moduleReplacement.obj M ⊗ P.moduleReplacement.obj N) := rfl

/-- A coefficient map is represented by the actual left tensor of its replacement map. -/
theorem derivedTensorModules_obj_map (M : ModuleCat.{u} R) {N N' : ModuleCat.{u} R}
    (g : N ⟶ N') :
    (P.derivedTensorModules.obj M).map g =
      DerivedCategory.Q.map (P.moduleReplacement.obj M ◁ P.moduleReplacement.map g) := rfl

/-- A map in the first module argument is represented by the actual right tensor of its
replacement map. -/
theorem derivedTensorModules_map_app {M M' : ModuleCat.{u} R}
    (f : M ⟶ M') (N : ModuleCat.{u} R) :
    (P.derivedTensorModules.map f).app N =
      DerivedCategory.Q.map (P.moduleReplacement.map f ▷ P.moduleReplacement.obj N) := rfl

end KFlatReplacement

end ModuleCat.DerivedTensor

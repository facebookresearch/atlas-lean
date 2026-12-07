/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactoryNaturality
public import Mathlib.CategoryTheory.Abelian.Projective.Extend

/-!
# Actual bounded-above projective module replacements

Native enough-projectives constructs projective resolutions of modules. Their degree-negated
cochain representatives are bounded above, degreewise projective and K-projective. The native
projective lifts form a functor in the homotopy category, with a natural actual augmentation
to modules in degree zero. Localization turns that augmentation into a natural isomorphism.

These are earned replacement objects and maps. This file does not attach an unproved uniform
K-flatness property to them. Tensor computation on modules is the actual native left-derived
construction in `ModuleFactory`, independently of a global unbounded replacement model.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

open KFlatReplacement

variable {R : Type u} [CommRing R]

/-- A chosen native module resolution, represented as an actual bounded-above cochain complex. -/
abbrev moduleProjectiveCochain (M : ModuleCat.{u} R) : Complex R :=
  (projectiveResolution M).cochainComplex

instance moduleProjectiveCochain_projective (M : ModuleCat.{u} R) (i : ℤ) :
    Projective ((moduleProjectiveCochain M).X i) := inferInstance

instance moduleProjectiveCochain_flat (M : ModuleCat.{u} R) (i : ℤ) :
    Module.Flat R ((moduleProjectiveCochain M).X i) := inferInstance

instance moduleProjectiveCochain_boundedAbove (M : ModuleCat.{u} R) :
    (moduleProjectiveCochain M).IsStrictlyLE 0 := inferInstance

instance moduleProjectiveCochain_kProjective (M : ModuleCat.{u} R) :
    (moduleProjectiveCochain M).IsKProjective := inferInstance

/-- The actual chosen resolution augmentation to the original module in degree zero. -/
abbrev moduleProjectiveCochainAugmentation (M : ModuleCat.{u} R) :
    moduleProjectiveCochain M ⟶ (moduleComplex (R := R)).obj M :=
  (projectiveResolution M).π'

instance moduleProjectiveCochainAugmentation_quasiIso (M : ModuleCat.{u} R) :
    QuasiIso (moduleProjectiveCochainAugmentation M) := inferInstance

/-- Any compatible actual projective lift commutes with the actual extended augmentations.
The compatibility is only the original degree-zero projective lifting equation. -/
theorem projectiveAugmentation_naturality
    {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (Q : ProjectiveResolution M) (Q' : ProjectiveResolution M')
    (φ : Q.complex ⟶ Q'.complex)
    (comm : φ.f 0 ≫ Q'.π.f 0 = Q.π.f 0 ≫ f) :
    HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat ≫
        projectiveAugmentation Q' =
      projectiveAugmentation Q ≫ (moduleComplex (R := R)).map f := by
  let ψ : ProjectiveResolution.Hom Q Q' f :=
    { hom := φ
      hom_f_zero_comp_π_f_zero := by
        simpa only [ChainComplex.single₀_map_f_zero] using comm }
  exact ψ.hom'_comp_π'


/-- The actual bounded-above projective replacements form a functor in the cochain
homotopy category, using native extension of the native projective-resolution functor. -/
abbrev moduleProjectiveCochainReplacements : ModuleCat.{u} R ⥤
    HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ) :=
  moduleProjectiveReplacements R ⋙
    ComplexShape.embeddingDownNat.extendHomotopyFunctor (ModuleCat.{u} R)

/-- The representatives of the replacement functor are the actual chosen cochain complexes. -/
theorem moduleProjectiveCochainReplacements_obj (M : ModuleCat.{u} R) :
    (moduleProjectiveCochainReplacements (R := R)).obj M =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj
        (moduleProjectiveCochain M) := rfl

/-- A replacement map is the homotopy class of the actual extended native projective lift. -/
theorem moduleProjectiveCochainReplacements_map {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (moduleProjectiveCochainReplacements (R := R)).map f =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map
        (HomologicalComplex.extendMap
          (ProjectiveResolution.lift f (projectiveResolution M) (projectiveResolution M'))
          ComplexShape.embeddingDownNat) := rfl

/-- The actual bounded-projective replacement augmentation is natural modulo homotopy.
No strict cochain-level choice of projective lifts is asserted to satisfy the functor laws. -/
def moduleProjectiveCochainAugmentationNat :
    moduleProjectiveCochainReplacements (R := R) ⟶
      moduleComplex (R := R) ⋙
        HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ) where
  app M := (HomotopyCategory.quotient _ _).map (moduleProjectiveCochainAugmentation M)
  naturality {M M'} f := by
    change (HomotopyCategory.quotient _ _).map _ ≫
        (HomotopyCategory.quotient _ _).map _ =
      (HomotopyCategory.quotient _ _).map _ ≫
        (HomotopyCategory.quotient _ _).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (HomotopyCategory.quotient _ _).map
      (projectiveAugmentation_naturality f _ _ _
        (ProjectiveResolution.lift_commutes_zero f _ _))

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- The localized replacement augmentation gives the original module in degree zero,
functorially. Each component is an isomorphism because the actual augmentation is a QI. -/
def moduleProjectiveDerivedAugmentationIso :
    moduleProjectiveCochainReplacements (R := R) ⋙ DerivedCategory.Qh ≅
      moduleComplex (R := R) ⋙ DerivedCategory.Q := by
  let α := whiskerRight (moduleProjectiveCochainAugmentationNat (R := R)) DerivedCategory.Qh ≫
    whiskerLeft (moduleComplex (R := R))
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom
  have hα (M : ModuleCat.{u} R) : IsIso (α.app M) := by
    change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        (moduleProjectiveCochainAugmentation M)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app _)
    rw [(DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality
      (moduleProjectiveCochainAugmentation M)]
    infer_instance
  letI : ∀ M, IsIso (α.app M) := hα
  letI : IsIso α := NatIso.isIso_of_isIso_app α
  exact asIso α

/-- If a global unbounded replacement model is supplied, the native bounded-projective
module representatives earn K-flatness from its actual QI and projective lifting. The
construction of the module factory and its actual augmentation remains independent of P. -/
theorem moduleProjectiveCochain_isKFlat (P : KFlatReplacement R) (M : ModuleCat.{u} R) :
    IsKFlat (moduleProjectiveCochain M) :=
  P.isKFlat_extend_projective (moduleProjectiveComplex R M)

end ModuleCat.DerivedTensor

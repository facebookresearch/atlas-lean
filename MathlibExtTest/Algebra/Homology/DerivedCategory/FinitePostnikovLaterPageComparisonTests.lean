/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.PageQuasiIsoComparison
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovFullCoefficientTests
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovForgetTargetTests

/-!
# Later-page comparison for a nonidentity residue-four coefficient

The original integer-module spectral sequence has a coefficient-three full
morphism. It is an involution because nine is one in the residue-four ring.
Its initial page is a quasi-isomorphism, and the one-page comparison criterion
gives isomorphisms on every later page.

The same nonzero coefficient acts on arbitrary constant indexed families and
after the exact integer-module forgetful functor. The original class detects
three, so these comparisons retain a nonidentity action.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovLaterPageComparison

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- Nine and one give the same scalar transformation on every original
residue-four module, including the coefficient functor's integer modules. -/
private theorem coefficient_nine_one : coefficient 9 = coefficient 1 := by
  apply NatTrans.ext
  funext N
  apply ModuleCat.hom_ext
  ext x
  change (9 : ℕ) • x = (1 : ℕ) • x
  calc
    _ = (9 : R) • x := (Nat.cast_smul_eq_nsmul R 9 x).symm
    _ = (1 : R) • x := by rw [show (9 : R) = 1 by decide]
    _ = _ := Nat.cast_smul_eq_nsmul R 1 x

/-- The actual coefficient-three full map is its own inverse. -/
theorem full_three_involution : full 3 ≫ full 3 = 𝟙 (spectralSequence F A) := by
  rw [full_comp]
  change full 9 = 𝟙 _
  have h : full 9 = full 1 := by
    unfold full
    rw [coefficient_nine_one]
  rw [h, full_one]

/-- The original full map is invertible by the computed residue-four involution. -/
local instance full_three_isIso : IsIso (full 3) where
  out := ⟨full 3, full_three_involution, full_three_involution⟩

/-- The initial comparison is a quasi-isomorphism on the original second page. -/
local instance initialPage_three_quasiIso : QuasiIso ((full 3).hom 2) := by
  letI : IsIso ((full 3).hom 2) := inferInstanceAs (IsIso
    ((CategoryTheory.SpectralSequence.pageFunctor D _ 2 2 (le_refl _)).map (full 3)))
  infer_instance

/-- A quasi-isomorphism on the original second page gives invertibility
on page `3 + n` through the actual successor maps. -/
theorem laterPage_three_isIso (n : ℕ) : IsIso ((full 3).hom (3 + (n : ℤ)) (by lia)) :=
  CategoryTheory.SpectralSequence.isIso_hom_successor_add_nat_of_quasiIso
    (full 3) 2 (le_refl _) n

/-- The third-page comparison also detects the original second-page
quasi-isomorphism by the converse one-page criterion. -/
theorem initialPage_three_from_successor : QuasiIso ((full 3).hom 2) := by
  apply (CategoryTheory.SpectralSequence.quasiIso_hom_iff_isIso_successor
    (full 3) 2 (le_refl _)).mpr
  exact laterPage_three_isIso 0

/-- Every propagated page comparison keeps the original scalar-three inverse. -/
theorem laterPage_three_involution (n : ℕ) :
    (full 3).hom (3 + (n : ℤ)) (by lia) ≫ (full 3).hom (3 + (n : ℤ)) (by lia) = 𝟙 _ := by
  have h := congrArg (fun φ : spectralSequence F A ⟶ spectralSequence F A =>
    φ.hom (3 + (n : ℤ)) (by lia)) full_three_involution
  simpa only [CategoryTheory.SpectralSequence.comp_hom,
    CategoryTheory.SpectralSequence.id_hom] using h

/-- The initial action is distinct from the identity on the same nonzero class. -/
theorem initialPage_three_ne_identity : (full 3).hom 2 ≠ 𝟙 _ := by
  intro h
  have hx := full_three_read
  simp only [h, HomologicalComplex.id_f, ModuleCat.id_apply, pageClass_read] at hx
  exact (by decide : (1 : R) ≠ 3) hx

variable {J : Type*} [Category* J]

/-- The original full sequence is retained at each object of the index category. -/
abbrev family : J ⥤ CategoryTheory.SpectralSequence D _ 2 :=
  (Functor.const J).obj (spectralSequence F A)

/-- Coefficient three is the same actual full morphism at each family object. -/
def familyThree : family ⟶ family := (Functor.const J).map (full 3)

/-- Each initial family component is the computed second-page quasi-isomorphism. -/
local instance family_initialPage_quasiIso : ∀ j, QuasiIso ((familyThree.app j).hom 2) :=
  fun _ => initialPage_three_quasiIso

/-- The original arbitrary family comparison becomes a natural isomorphism
on every page `3 + n`. -/
theorem laterPage_familyThree_isIso (n : ℕ) : IsIso (Functor.whiskerRight familyThree
    (CategoryTheory.SpectralSequence.pageFunctor D _ 2 (3 + (n : ℤ)) (by lia))) :=
  CategoryTheory.SpectralSequence.isIso_whiskerRight_laterPage_of_quasiIso
    familyThree 2 (le_refl _) n

/-- The native integer-module forgetful equivalence is the exact target functor. -/
abbrev T := MathlibExtTest.FinitePostnikovForgetTarget.T

local instance exactTarget_additive : T.Additive := inferInstance
local instance exactTarget_finiteLimits : PreservesFiniteLimits T := inferInstance
local instance exactTarget_finiteColimits : PreservesFiniteColimits T := inferInstance

/-- Finite exactness of the forgetful equivalence preserves page homology. -/
local instance exactTarget_preservesHomology : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Exact target transport preserves the later-page natural isomorphism
of the same original indexed family. -/
theorem laterPage_mappedFamilyThree_isIso (n : ℕ) : IsIso (Functor.whiskerRight
    (Functor.whiskerRight familyThree T.mapSpectralSequenceFunctor)
    (CategoryTheory.SpectralSequence.pageFunctor AddCommGrpCat.{0} _ 2
      (3 + (n : ℤ)) (by lia))) :=
  Functor.isIso_whiskerRight_mapped_laterPage_of_quasiIso T
    familyThree 2 (le_refl _) n

/-- The actual mapped coefficient-three component retains readout three
on the original integer-module generator after forgetting. -/
theorem mapped_initialPage_three_read : (T.map pageReader).hom
    ((T.map (((full 3).hom 2).f (0, 0))).hom
      (pageClass : T.obj (((spectralSequence F A).page 2).X (0, 0)))) = (3 : R) := by
  change pageReader.hom ((((full 3).hom 2).f (0, 0)).hom pageClass) = (3 : R)
  exact full_three_read

end MathlibExtTest.FinitePostnikovLaterPageComparison

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovFiniteWindow
import Mathlib.Tactic

/-!
# Original cutoff restrictions of finite Postnikov image windows

An inclusion of finite index sets retains every original integer cutoff
a+i. The original finite image diagram, cocone and coefficient maps
restrict along this inclusion without changing the original target.
If the smaller last cutoff already lies above the homology degree, its
restricted cocone is colimiting and its coefficient descent is the same
original derived-homology map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

/-- The actual finite index inclusion preserves the original index value. -/
def nativeRightDerivedPostnikovFiniteRestriction {N K : ℕ} (h : N ≤ K) :
    Fin (N+1) ⥤ Fin (K+1) where
  obj i := Fin.castLE (Nat.succ_le_succ h) i
  map {i j} f := homOfLE (by
    change i.val ≤ j.val
    exact leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The smaller original integer cutoffs are the literal restriction
of the larger original integer cutoffs. -/
theorem nativeRightDerivedPostnikovFiniteIndex_restriction
    (a : ℤ) {N K : ℕ} (h : N ≤ K) :
    nativeRightDerivedPostnikovFiniteRestriction h ⋙
        nativeRightDerivedPostnikovFiniteIndex a K =
      nativeRightDerivedPostnikovFiniteIndex a N := rfl

/-- Restriction retains identity on the original finite index set. -/
@[simp]
theorem nativeRightDerivedPostnikovFiniteRestriction_id (N : ℕ) :
    nativeRightDerivedPostnikovFiniteRestriction (show N ≤ N from le_rfl) =
      𝟭 (Fin (N+1)) := rfl

/-- Two actual finite index restrictions compose to their original inclusion. -/
theorem nativeRightDerivedPostnikovFiniteRestriction_comp
    {N K L : ℕ} (hNK : N ≤ K) (hKL : K ≤ L) :
    nativeRightDerivedPostnikovFiniteRestriction hNK ⋙
        nativeRightDerivedPostnikovFiniteRestriction hKL =
      nativeRightDerivedPostnikovFiniteRestriction (hNK.trans hKL) := rfl

/-- The original finite image diagram is unchanged at every retained cutoff. -/
theorem nativeRightDerivedPostnikovFiniteWindowDiagram_restriction
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) :
    nativeRightDerivedPostnikovFiniteRestriction h ⋙
        nativeRightDerivedPostnikovFiniteWindowDiagram F X n a K =
      nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N := rfl

/-- The restriction comparison uses the identity maps of all original
image levels. -/
def nativeRightDerivedPostnikovFiniteWindowRestrictionIso
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) :
    nativeRightDerivedPostnikovFiniteRestriction h ⋙
        nativeRightDerivedPostnikovFiniteWindowDiagram F X n a K ≅
      nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N :=
  Iso.refl _

/-- Every retained image-level comparison is the actual identity morphism. -/
@[simp]
theorem nativeRightDerivedPostnikovFiniteWindowRestrictionIso_hom_app
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) (i : Fin (N+1)) :
    (nativeRightDerivedPostnikovFiniteWindowRestrictionIso F X n a h).hom.app i =
      𝟙 ((nativeRightDerivedPostnikovFiniteWindowDiagram F X n a N).obj i) := rfl

/-- Restriction retains the original image inclusion into the original
right-derived homology target. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFiniteWindowRestrictionIso_ι
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) (i : Fin (N+1)) :
    (nativeRightDerivedPostnikovFiniteWindowRestrictionIso F X n a h).hom.app i ≫
        (nativeRightDerivedPostnikovFiniteWindowCocone F X n a N).ι.app i =
      (nativeRightDerivedPostnikovFiniteWindowCocone F X n a K).ι.app
        ((nativeRightDerivedPostnikovFiniteRestriction h).obj i) :=
  Category.id_comp _

/-- The original finite cocone is literally the retained part of the
larger cocone, with the same original target and source maps. -/
theorem nativeRightDerivedPostnikovFiniteWindowCocone_restriction
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) :
    (nativeRightDerivedPostnikovFiniteWindowCocone F X n a K).whisker
        (nativeRightDerivedPostnikovFiniteRestriction h) =
      nativeRightDerivedPostnikovFiniteWindowCocone F X n a N := rfl

/-- A smaller full finite cutoff earns the colimit of the original
restricted cocone, independently of the larger window. -/
def nativeRightDerivedPostnikovFiniteWindowRestrictedIsColimit
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K)
    (hN : n < a+(N : ℤ)) :
    IsColimit ((nativeRightDerivedPostnikovFiniteWindowCocone F X n a K).whisker
      (nativeRightDerivedPostnikovFiniteRestriction h)) :=
  nativeRightDerivedPostnikovFiniteWindowIsColimit F X n a N hN

variable {F} {G : C ⥤ D} [G.Additive] (α : F ⟶ G)

/-- The actual finite-window coefficient transformation keeps its
original maps at every retained cutoff. -/
theorem nativeRightDerivedPostnikovFiniteWindowCoefficient_restriction
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) :
    Functor.whiskerLeft (nativeRightDerivedPostnikovFiniteRestriction h)
        (nativeRightDerivedPostnikovFiniteWindowCoefficient α X n a K) =
      nativeRightDerivedPostnikovFiniteWindowCoefficient α X n a N := rfl

/-- The original coefficient square commutes with the identity
comparison of the retained image levels. -/
@[reassoc]
theorem nativeRightDerivedPostnikovFiniteWindowRestrictionIso_coefficient
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) :
    Functor.whiskerLeft (nativeRightDerivedPostnikovFiniteRestriction h)
        (nativeRightDerivedPostnikovFiniteWindowCoefficient α X n a K) ≫
        (nativeRightDerivedPostnikovFiniteWindowRestrictionIso G X n a h).hom =
      (nativeRightDerivedPostnikovFiniteWindowRestrictionIso F X n a h).hom ≫
        nativeRightDerivedPostnikovFiniteWindowCoefficient α X n a N := by
  simp only [nativeRightDerivedPostnikovFiniteWindowRestrictionIso, Iso.refl_hom,
    Category.comp_id, Category.id_comp,
    nativeRightDerivedPostnikovFiniteWindowCoefficient_restriction]

/-- Restriction keeps the original coefficient cocone and target. -/
theorem nativeRightDerivedPostnikovFiniteWindowCoefficientCocone_restriction
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K) :
    (nativeRightDerivedPostnikovFiniteWindowCoefficientCocone α X n a K).whisker
        (nativeRightDerivedPostnikovFiniteRestriction h) =
      nativeRightDerivedPostnikovFiniteWindowCoefficientCocone α X n a N := rfl

/-- The actual restricted coefficient descent retains the original
derived-homology coefficient map. -/
theorem nativeRightDerivedPostnikovFiniteWindowRestricted_desc_coefficient
    (X : DerivedCategory.Plus C) (n a : ℤ) {N K : ℕ} (h : N ≤ K)
    (hN : n < a+(N : ℤ)) :
    (nativeRightDerivedPostnikovFiniteWindowRestrictedIsColimit F X n a h hN).desc
        ((nativeRightDerivedPostnikovFiniteWindowCoefficientCocone α X n a K).whisker
          (nativeRightDerivedPostnikovFiniteRestriction h)) =
      (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app X) :=
  nativeRightDerivedPostnikovFiniteWindow_desc_coefficient α X n a N hN

end CategoryTheory.Functor

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CompositionNaturality
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Morphism properties of exact target coefficient transformations

For additive `F : C ⥤ D`, homology-preserving additive target functors `U,V : D ⥤ E`
and `τ : U ⟶ V`, the canonical postcomposition comparisons identify the arrow
`Rⁿ(F ⋙ τ)_X` with `τ_(RⁿF(X))`. Every morphism property invariant under arrow
isomorphisms therefore transfers between these arrows. In particular, pointwise
epic or monic coefficient changes give inclusions of derived supports and transport
uniform upper bounds in the corresponding direction.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (U V : D ⥤ E) [U.Additive] [V.Additive]
  [U.PreservesHomology] [V.PreservesHomology] (τ : U ⟶ V)

/-- The canonical comparisons transport any arrow-isomorphism-invariant
morphism property between `Rⁿ(F ⋙ τ)_X` and `τ_(RⁿF(X))`. -/
theorem rightDerived_postcomposition_property_iff
    (P : MorphismProperty E) [P.RespectsIso] (n : ℕ) (X : C) :
    P ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) ↔
      P (τ.app ((F.rightDerived n).obj X)) :=
  P.arrow_mk_iso_iff (Arrow.isoMk
    ((F.rightDerivedCompIso U n).app X) ((F.rightDerivedCompIso V n).app X)
    (rightDerivedCompIso_hom_naturality_target_app F U V τ n X).symm)

/-- Monicity of the derived coefficient map is detected by the original
coefficient transformation evaluated on `RⁿF(X)`. -/
theorem rightDerived_postcomposition_mono_iff (n : ℕ) (X : C) :
    Mono ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) ↔
      Mono (τ.app ((F.rightDerived n).obj X)) := by
  simpa only [MorphismProperty.monomorphisms.iff] using
    rightDerived_postcomposition_property_iff F U V τ (MorphismProperty.monomorphisms E) n X

/-- Epicity of the derived coefficient map is detected by the original
coefficient transformation evaluated on `RⁿF(X)`. -/
theorem rightDerived_postcomposition_epi_iff (n : ℕ) (X : C) :
    Epi ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) ↔
      Epi (τ.app ((F.rightDerived n).obj X)) := by
  simpa only [MorphismProperty.epimorphisms.iff] using
    rightDerived_postcomposition_property_iff F U V τ (MorphismProperty.epimorphisms E) n X

/-- Invertibility of the derived coefficient map is detected at the original
coefficient transformation on `RⁿF(X)`, without assuming `τ` invertible elsewhere. -/
theorem rightDerived_postcomposition_isIso_iff (n : ℕ) (X : C) :
    IsIso ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) ↔
      IsIso (τ.app ((F.rightDerived n).obj X)) := by
  simpa only [MorphismProperty.isomorphisms.iff] using
    rightDerived_postcomposition_property_iff F U V τ (MorphismProperty.isomorphisms E) n X

/-- A pointwise epic change between homology-preserving additive target
functors cannot create a new derived support degree at its target. -/
theorem rightDerived_support_subset_of_postcomposition_epi
    (hτ : ∀ Y : D, Epi (τ.app Y)) :
    FunctorFamily.support (F ⋙ V).rightDerived ⊆
      FunctorFamily.support (F ⋙ U).rightDerived := by
  rintro n ⟨X, hX⟩
  refine ⟨X, fun h => hX ?_⟩
  letI : Epi ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) :=
    (rightDerived_postcomposition_epi_iff F U V τ n X).mpr (hτ _)
  exact IsZero.of_epi ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) h

/-- A pointwise monic change between homology-preserving additive target
functors preserves each support witness of its source. -/
theorem rightDerived_support_subset_of_postcomposition_mono
    (hτ : ∀ Y : D, Mono (τ.app Y)) :
    FunctorFamily.support (F ⋙ U).rightDerived ⊆
      FunctorFamily.support (F ⋙ V).rightDerived := by
  rintro n ⟨X, hX⟩
  refine ⟨X, fun h => hX ?_⟩
  letI : Mono ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) :=
    (rightDerived_postcomposition_mono_iff F U V τ n X).mpr (hτ _)
  exact IsZero.of_mono ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) h

/-- A uniform cohomological upper bound passes to the target of a pointwise
epic change between homology-preserving additive coefficient functors. -/
theorem rightDerived_vanishesAbove_of_postcomposition_epi
    (hτ : ∀ Y : D, Epi (τ.app Y)) (d : ℕ)
    (h : FunctorFamily.VanishesAbove (F ⋙ U).rightDerived d) :
    FunctorFamily.VanishesAbove (F ⋙ V).rightDerived d := by
  intro n hn X
  letI : Epi ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) :=
    (rightDerived_postcomposition_epi_iff F U V τ n X).mpr (hτ _)
  exact IsZero.of_epi ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) (h n hn X)

/-- A uniform cohomological upper bound reflects from the target of a
pointwise monic change between homology-preserving additive coefficient functors. -/
theorem rightDerived_vanishesAbove_of_postcomposition_mono
    (hτ : ∀ Y : D, Mono (τ.app Y)) (d : ℕ)
    (h : FunctorFamily.VanishesAbove (F ⋙ V).rightDerived d) :
    FunctorFamily.VanishesAbove (F ⋙ U).rightDerived d := by
  intro n hn X
  letI : Mono ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) :=
    (rightDerived_postcomposition_mono_iff F U V τ n X).mpr (hτ _)
  exact IsZero.of_mono ((NatTrans.rightDerived (whiskerLeft F τ) n).app X) (h n hn X)

end CategoryTheory.Functor

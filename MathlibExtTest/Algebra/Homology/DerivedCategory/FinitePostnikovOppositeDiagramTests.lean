/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.OppositeDiagram
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovFullDualityTests
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Tactic.FinCases

/-!
# An integer coefficient-two diagram under opposite

The original residue-four spectral object is placed at both ends of a genuine
two-node diagram whose arrow is its coefficient-two map. The same map at both
endpoints gives a commuting transformation of this diagram.

The full opposite diagram comparison retains the original integer-class reader
through both its forward and inverse maps. Its value is two, hence nonzero, and
its full morphism retains the second-to-third-page homology equation.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovOppositeDiagram

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite
open MathlibExtTest.FinitePostnikovSpectralObjectOpposite
open MathlibExtTest.FinitePostnikovFullDuality

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- The two-node diagram has the original spectral object at both endpoints
and the original coefficient-two map as its nonidentity arrow. -/
abbrev diagram := ComposableArrows.mk₁ (phi 2)

/-- Both endpoints retain the original native support conditions. -/
local instance diagram_support : ∀ j, (diagram.obj j).HasSpectralSequence data :=
  fun j => by
    fin_cases j <;> change I.HasSpectralSequence data <;> infer_instance

/-- Coefficient two at both endpoints gives a transformation of the same
two-node diagram, with its square given by the same composite on both sides. -/
def doubling : diagram ⟶ diagram :=
  ComposableArrows.homMk₁ (phi 2) (phi 2) (by
    change phi 2 ≫ phi 2 = phi 2 ≫ phi 2
    rfl)

/-- Reverse the two-node indexing category and the original spectral-object
intervals using the existing opposite functor. -/
abbrev reversedDiagram := diagram.op ⋙
  CategoryTheory.Abelian.SpectralObject.opFunctor (C := D) (I := ℤ)

/-- Reversed support is obtained from the original endpoint support. -/
local instance reversedDiagram_support :
    ∀ j, (reversedDiagram.obj j).HasSpectralSequence data.op :=
  fun j => by
    change (diagram.obj (Opposite.unop j)).op.HasSpectralSequence data.op
    infer_instance

/-- The reversed commuting transformation retains the same coefficient-two
component maps, now in the opposite category. -/
abbrev reversedDoubling := Functor.whiskerRight (NatTrans.op doubling)
  (CategoryTheory.Abelian.SpectralObject.opFunctor (C := D) (I := ℤ))

/-- The full diagram comparison uses the existing original full opposite
comparison at both endpoints. -/
abbrev diagramIso :=
  CategoryTheory.Abelian.SpectralObject.opSpectralSequenceDiagramIso data diagram

/-- The diagram's genuine arrow induces the original full coefficient-two map. -/
theorem diagram_arrow_full :
    (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagram data diagram).map
        (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = full 2 := by
  change (phi 2).spectralSequenceMap data = full 2
  exact original_full 2

/-- The first component of the diagram transformation is the same original
full coefficient-two morphism. -/
theorem diagram_doubling_zero_full :
    (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data doubling).app 0 =
      full 2 := by
  change (phi 2).spectralSequenceMap data = full 2
  exact original_full 2

/-- The second component of the commuting diagram transformation retains the
same full coefficient-two morphism. -/
theorem diagram_doubling_one_full :
    (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data doubling).app 1 =
      full 2 := by
  change (phi 2).spectralSequenceMap data = full 2
  exact original_full 2

/-- The original nonidentity diagram transformation commutes with the full
opposite comparison as an equality of natural transformations. -/
theorem diagram_two_square :
    CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data.op
        reversedDoubling ≫ diagramIso.hom =
      diagramIso.hom ≫ Functor.whiskerRight
        (NatTrans.op
          (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data doubling))
        (CategoryTheory.SpectralSequence.opFunctor (C := D) (c := _) (r₀ := 2)) := by
  exact CategoryTheory.Abelian.SpectralObject.opSpectralSequenceDiagramIso_naturality
    data doubling

/-- Apply the original class and reader through both diagram-comparison
directions and the reversed coefficient-two transformation at the first node. -/
def diagramReadout : Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫ ((diagramIso.inv.app (Opposite.op (0 : Fin 2))).hom 2).f (0, 0) ≫
    (((CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data.op
      reversedDoubling).app (Opposite.op (0 : Fin 2))).hom 2).f (0, 0) ≫
    ((diagramIso.hom.app (Opposite.op (0 : Fin 2))).hom 2).f (0, 0) ≫ rawClass.op

/-- The diagram construction retains the original full-comparison readout
arrow, using the same class and the same coefficient action. -/
theorem diagramReadout_eq : diagramReadout = fullReadout := by
  change pageReader.op ≫ (fullIso.inv.hom 2).f (0, 0) ≫
      ((nativeFull 2).hom 2).f (0, 0) ≫ (fullIso.hom.hom 2).f (0, 0) ≫ rawClass.op = fullReadout
  rfl

/-- The full opposite diagram sends the original integer generator to two. -/
theorem diagramReadout_two : diagramReadout.unop.hom 1 = (2 : R) := by
  rw [diagramReadout_eq]
  exact fullReadout_two

/-- The transported original-class readout is nonzero. -/
theorem diagramReadout_ne_zero : diagramReadout ≠ 0 := by
  rw [diagramReadout_eq]
  exact fullReadout_ne_zero

/-- The full diagram comparison at the first node retains the original
second-to-third-page successor-homology equation at every page coordinate. -/
theorem diagram_two_three (pq : ℤ × ℤ) :
    HomologicalComplex.homologyMap
        ((diagramIso.hom.app (Opposite.op (0 : Fin 2))).hom 2) pq ≫
          (opSequence.iso 2 3 pq).hom =
      (nativeOpSequence.iso 2 3 pq).hom ≫
        ((diagramIso.hom.app (Opposite.op (0 : Fin 2))).hom 3).f pq :=
  (diagramIso.hom.app (Opposite.op (0 : Fin 2))).comm 2 3 pq

end MathlibExtTest.FinitePostnikovOppositeDiagram

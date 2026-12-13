/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.DiagramReindexing
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovOppositeDiagramTests
public import Mathlib.Tactic.FinCases

/-!
# A noninvertible change of index for the integer coefficient diagram

The constant index functors at zero and one are joined by the noninvertible
arrow of the two-node index category. The original coefficient-two diagram
sends this index transformation to its actual coefficient-two map.

Transport through both reindexing comparisons retains that map and its
composition with the original endpoint doubling. The original full opposite
charts retain the nonzero integer-class readout two and the second-to-third-page
successor equation.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovDiagramReindexing

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovOpposite
open MathlibExtTest.FinitePostnikovSpectralObjectOpposite
open MathlibExtTest.FinitePostnikovFullDuality
open MathlibExtTest.FinitePostnikovOppositeDiagram

local instance source_derivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance target_derivedCategory : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

/-- Pulling back uses the same original support at both endpoints. -/
local instance originalDiagram_support : ∀ j, (diagram.obj j).HasSpectralSequence data :=
  fun j => by fin_cases j <;> change I.HasSpectralSequence data <;> infer_instance

/-- The first constant index functor selects the original zero endpoint. -/
abbrev lowerIndex := (Functor.const (Fin 2)).obj (0 : Fin 2)

/-- The second constant index functor selects the original one endpoint. -/
abbrev upperIndex := (Functor.const (Fin 2)).obj (1 : Fin 2)

/-- The actual zero-to-one index arrow joins these constant functors. -/
def indexChange : lowerIndex ⟶ upperIndex :=
  (Functor.const (Fin 2)).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- Pullback along any index functor uses the original supported image object. -/
local instance pulledDiagram_support (L : Fin 2 ⥤ Fin 2) :
    ∀ j, ((L ⋙ diagram).obj j).HasSpectralSequence data :=
  fun j => by change (diagram.obj (L.obj j)).HasSpectralSequence data; infer_instance

/-- The index transformation is not invertible: an inverse component would
give the impossible reverse inequality between the two indices. -/
theorem indexChange_not_isIso : ¬ IsIso indexChange := by
  intro h
  letI : IsIso indexChange := h
  have h₁₀ : (1 : Fin 2) ≤ 0 := leOfHom (inv (indexChange.app (0 : Fin 2)))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h₁₀

/-- The index transformation induces a full map between the two pulled-back
sequence diagrams through the original diagram arrow. -/
abbrev pulledMap := CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data
  (Functor.whiskerRight indexChange diagram)

/-- The original lower-index diagram is compared using the same native recipe. -/
abbrev lowerComparison :=
  CategoryTheory.Abelian.SpectralObject.reindexSpectralSequenceDiagramIso data lowerIndex diagram

/-- The upper-index comparison retains the same native support and page bound. -/
abbrev upperComparison :=
  CategoryTheory.Abelian.SpectralObject.reindexSpectralSequenceDiagramIso data upperIndex diagram

/-- Transport the actual pulled-back full map through the inverse lower and
forward upper reindexing comparisons. -/
def transportedMap := (lowerComparison.inv ≫ pulledMap) ≫ upperComparison.hom

/-- The transported map is the original full diagram map of the noninvertible
index transformation, by canonical index naturality. -/
theorem transportedMap_eq :
    transportedMap = Functor.whiskerRight indexChange
      (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagram data diagram) := by
  change (lowerComparison.inv ≫ pulledMap) ≫ upperComparison.hom = _
  rw [Category.assoc,
    CategoryTheory.Abelian.SpectralObject.reindexSpectralSequenceDiagramIso_index_naturality,
    Iso.inv_hom_id_assoc]

/-- Every transported component is the original full coefficient-two morphism. -/
theorem transportedMap_app (j : Fin 2) : transportedMap.app j = full 2 := by
  rw [transportedMap_eq]
  change (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagram data diagram).map
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = full 2
  exact diagram_arrow_full

/-- Composing the actual index map with endpoint doubling retains composition
of the two original full coefficient morphisms at every pulled-back index. -/
theorem pulledComposite_app (j : Fin 2) :
    (CategoryTheory.Abelian.SpectralObject.spectralSequenceDiagramMap data
      (Functor.whiskerRight indexChange diagram ≫
        Functor.whiskerLeft upperIndex doubling)).app j = full 2 ≫ full 2 := by
  change (phi 2 ≫ phi 2).spectralSequenceMap data = full 2 ≫ full 2
  simp only [Hom.spectralSequenceMap_comp, original_full]

/-- The original class reader is applied through the opposite of the full map
transported using both reindexing comparison directions. -/
def reindexedReadout : Opposite.op (F.obj M) ⟶ Opposite.op (ModuleCat.of ℤ ℤ) :=
  pageReader.op ≫
    ((CategoryTheory.SpectralSequence.opMap (transportedMap.app (0 : Fin 2))).hom 2).f (0, 0) ≫
      rawClass.op

/-- The reindexed map retains the original full opposite chart's readout arrow. -/
theorem reindexedReadout_eq_full : reindexedReadout = fullReadout := by
  have h : reindexedReadout = opReadout := by
    simp only [reindexedReadout, transportedMap_app, opReadout, opFull]
  exact h.trans ((fullReadout_eq.trans nativeOpReadout_eq).symm)

/-- The noninvertible index transformation retains the original value two. -/
theorem reindexedReadout_two : reindexedReadout.unop.hom 1 = (2 : R) := by
  rw [reindexedReadout_eq_full]
  exact fullReadout_two

/-- The transported original-class readout remains nonzero. -/
theorem reindexedReadout_ne_zero : reindexedReadout ≠ 0 := by
  rw [reindexedReadout_eq_full]
  exact fullReadout_ne_zero

/-- The original second-to-third-page successor equation holds for the same
transported full opposite morphism at every page coordinate. -/
theorem reindexed_two_three (pq : ℤ × ℤ) :
    let f := CategoryTheory.SpectralSequence.opMap (transportedMap.app (0 : Fin 2))
    HomologicalComplex.homologyMap (f.hom 2) pq ≫ (opSequence.iso 2 3 pq).hom =
      (opSequence.iso 2 3 pq).hom ≫ (f.hom 3).f pq :=
  (CategoryTheory.SpectralSequence.opMap (transportedMap.app (0 : Fin 2))).comm 2 3 pq

end MathlibExtTest.FinitePostnikovDiagramReindexing

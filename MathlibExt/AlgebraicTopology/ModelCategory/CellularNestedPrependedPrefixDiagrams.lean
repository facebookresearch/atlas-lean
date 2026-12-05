/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedCompletedFrontDiagrams
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixDiagram

/-!
# The actual comparison of two nested prepended closed prefix diagrams

Compare the two named prefixes on the common completed raw order, allowing
independent suffixes on the two sides. The comparison uses the original
nested pushout map at the cutoff and commutes with every actual prefix leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

open CellularOriginalClosedPrefixDiagram (prefixDiagram prefixDiagram_eq prefixDiagram_top_chart)
open CellularOriginalPrependedCutoffCells (history rawCutoff)
open EffectiveCellularSubcomplexExtension (prefixComplex)
open EffectiveCellularSubcomplexContainment (SupportLE)
open CellularNestedRawFrontComparison (a smallFront largeFront)

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)
  {JS JL : Type w} [LinearOrder JS] [OrderBot JS] [SuccOrder JS] [WellFoundedLT JS]
  [LinearOrder JL] [OrderBot JL] [SuccOrder JL] [WellFoundedLT JL]
  (KS : JS → OriginalInnerShape.{w}) (KL : JL → OriginalInnerShape.{w})
  {ZS ZL : C} {eS : pushout (a d hCell c s t hst) k ⟶ ZS} {eL : pushout s.inclusion k ⟶ ZL}
  (suffixS : TransfiniteCompositionOfShape JS eS) (suffixL : TransfiniteCompositionOfShape JL eL)
  (tailS : ∀ j : JS, RelativeCellComplex.{w} (fun _ : (KS j).carrier => d.I.homFamily)
    (suffixS.F.map (homOfLE (Order.le_succ j))))
  (tailL : ∀ j : JL, RelativeCellComplex.{w} (fun _ : (KL j).carrier => d.I.homFamily)
    (suffixL.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "smallRaw" => smallFront d hCell c s t hst k
local notation "largeRaw" => largeFront d hCell c s k
local notation "DS" => prefixDiagram KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "DL" => prefixDiagram KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "hS" => prefixDiagram_eq KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "hL" => prefixDiagram_eq KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "χS" => CellularOriginalPrependedClosedPrefix.chart d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "χL" => CellularOriginalPrependedClosedPrefix.chart d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "Δ" => CellularNestedCompletedFrontDiagrams.compare d hCell c s t hst k
local notation "q" => CellularNestedRawFrontComparison.comparison d hCell c s t hst k

/-- Conjugate the original completed comparison by the two exact prefix diagram charts. -/
def reindexedCompare : DS ⟶ DL := eqToHom hS ≫ Δ ≫ eqToHom (hL).symm

local notation "δ" => reindexedCompare d hCell c s t hst k KS KL
  suffixS suffixL tailS tailL emptySource emptyTarget hSource hTarget

/-- The original completed stage map reads back under the two prefix diagrams. -/
theorem reindexedCompare_app (j : WithTop O) :
    (δ).app j ≫ (eqToHom hL).app j = (eqToHom hS).app j ≫ (Δ).app j := by
  let α := eqToHom hS
  let β := eqToHom hL
  let back := eqToHom (hL).symm
  have invLeg : back.app j ≫ β.app j = 𝟙 _ := by
    have invNatural : back ≫ β = 𝟙 _ :=
      (eqToHom_trans (hL).symm hL).trans (eqToHom_refl _ _)
    exact congrArg (fun m => m.app j) invNatural
  change (α.app j ≫ (Δ).app j ≫ back.app j) ≫ β.app j = α.app j ≫ (Δ).app j
  exact (Category.assoc _ _ _).trans
    (congrArg (fun m => α.app j ≫ m)
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => (Δ).app j ≫ m) invLeg).trans (Category.comp_id _))))

/-- The greatest component is the same nested pushout map through the two cutoff charts. -/
theorem reindexedCompare_top : (δ).app ⊤ ≫ (χL).hom = (χS).hom ≫ q := by
  have hLeft := prefixDiagram_top_chart KS d smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget
  have hRight := prefixDiagram_top_chart KL d largeRaw suffixL tailL
    emptySource emptyTarget hSource hTarget
  have hTop := CellularNestedCompletedFrontDiagrams.compare_top d hCell c s t hst k
  exact (congrArg (fun m => (δ).app ⊤ ≫ m) hRight).symm.trans
    ((reindexedCompare_app d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget ⊤).trans (congrArg₂ (· ≫ ·) hLeft hTop))

/-- The two actual prefix cocones commute under the comparison on the common completed order. -/
theorem reindexedCompare_leg (j : WithTop O) :
    (DS).map (homOfLE (le_top : j ≤ ⊤)) ≫ (δ).app ⊤ =
      (δ).app j ≫ (DL).map (homOfLE (le_top : j ≤ ⊤)) :=
  (δ).naturality (homOfLE (le_top : j ≤ ⊤))

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

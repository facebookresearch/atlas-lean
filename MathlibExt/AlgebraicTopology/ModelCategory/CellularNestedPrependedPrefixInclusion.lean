/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedPrependedPrefixDiagrams
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixReindexed

/-!
# Compare the roots and endpoints of the original reindexed prefixes

The endpoint comparison is the original nested pushout map transported by
both existing cutoff charts. The same transformation on the completed order
commutes with the original bottom maps and with the entire endpoint cocones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular

namespace HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

open CellularOriginalClosedPrefixDiagram (prefixDiagram prefixDiagram_eq prefixDiagram_top_chart)
open CellularOriginalPrependedCutoffCells (rawComplete)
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
open CellularOriginalClosedPrefixAttachments (reindexedPrefix reindexedPrefix_bottom
  reindexedPrefix_endpoint)
open CellularOriginalClosedPrefixDiagram (prefixDiagram_eq)
open CellularNestedPrependedPrefixDiagrams (reindexedCompare reindexedCompare_app)

local notation "S" => reindexedPrefix d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "L" => reindexedPrefix d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "chartS" => CellularOriginalPrependedClosedPrefix.chart d KS smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "chartL" => CellularOriginalPrependedClosedPrefix.chart d KL largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "eS" => prefixDiagram_eq KS d smallRaw suffixS tailS
  emptySource emptyTarget hSource hTarget
local notation "eL" => prefixDiagram_eq KL d largeRaw suffixL tailL
  emptySource emptyTarget hSource hTarget
local notation "δ" => reindexedCompare d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget
local notation "Δ" => CellularNestedCompletedFrontDiagrams.compare d hCell c s t hst k
local notation "q" => CellularNestedRawFrontComparison.comparison d hCell c s t hst k

/-- The comparison on endpoints of the actual reindexed prefixes is the charted cutoff map. -/
abbrev prefixInclusion := (chartS).hom ≫ q ≫ (chartL).inv

local notation "incl" => prefixInclusion d hCell c s t hst k KS KL suffixS suffixL tailS tailL
  emptySource emptyTarget hSource hTarget

/-- The chosen prefix inclusion reads back the original nested pushout map. -/
theorem prefixInclusion_chart : incl ≫ (chartL).hom = (chartS).hom ≫ q := by
  let α := chartS
  let β := chartL
  change (α.hom ≫ q ≫ β.inv) ≫ β.hom = α.hom ≫ q
  exact (Category.assoc _ _ _).trans
    (congrArg (fun m => α.hom ≫ m) ((Category.assoc _ _ _).trans
      ((congrArg (fun m => q ≫ m) β.inv_hom_id).trans (Category.comp_id _))))

/-- The specified inclusion compares the actual reindexed endpoint legs. -/
theorem prefixInclusion_endpoint (j : WithTop O) :
    (S).incl.app j ≫ incl = (δ).app j ≫ (L).incl.app j := by
  let sCompleted := rawComplete d.I smallRaw emptySource emptyTarget hSource hTarget
  let lCompleted := rawComplete d.I largeRaw emptySource emptyTarget hSource hTarget
  let α := (eqToHom eS).app j
  let β := (eqToHom eL).app j
  let γ := (δ).app j
  let right := (chartL).hom
  have sLeg : (S).incl.app j ≫ (chartS).hom = α ≫ sCompleted.incl.app j :=
    reindexedPrefix_endpoint d KS smallRaw suffixS tailS
      emptySource emptyTarget hSource hTarget j
  have lLeg : (L).incl.app j ≫ right = β ≫ lCompleted.incl.app j :=
    reindexedPrefix_endpoint d KL largeRaw suffixL tailL
      emptySource emptyTarget hSource hTarget j
  have step : γ ≫ β = α ≫ (Δ).app j :=
    reindexedCompare_app d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget j
  have cocone : sCompleted.incl.app j ≫ q = (Δ).app j ≫ lCompleted.incl.app j :=
    ((congrArg (fun m => sCompleted.incl.app j ≫ m)
      (CellularNestedCompletedFrontDiagrams.compare_top d hCell c s t hst k)).symm.trans
      ((Δ).naturality (homOfLE (le_top : j ≤ (⊤ : WithTop O)))))
  have hIncl := prefixInclusion_chart d hCell c s t hst k KS KL suffixS suffixL tailS tailL
    emptySource emptyTarget hSource hTarget
  apply (cancel_mono right).1
  have leftWord : ((S).incl.app j ≫ incl) ≫ right = (α ≫ sCompleted.incl.app j) ≫ q :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => (S).incl.app j ≫ m) hIncl).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun m => m ≫ q) sLeg)))
  have middleWord : (α ≫ sCompleted.incl.app j) ≫ q =
      (γ ≫ β) ≫ lCompleted.incl.app j :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => α ≫ m) cocone).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun m => m ≫ lCompleted.incl.app j) step.symm)))
  have rightWord : (γ ≫ β) ≫ lCompleted.incl.app j = (γ ≫ (L).incl.app j) ≫ right :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => γ ≫ m) lLeg.symm).trans (Category.assoc _ _ _).symm)
  exact leftWord.trans (middleWord.trans rightWord)

/-- The same reindexed comparison also commutes with the chosen bottom maps. -/
theorem prefixInclusion_bottom : (S).isoBot.inv ≫ (δ).app ⊥ = (L).isoBot.inv := by
  let α := (eqToHom eS).app (⊥ : WithTop O)
  let e := (eqToIso eL).app (⊥ : WithTop O)
  let γ := (δ).app (⊥ : WithTop O)
  have hS := reindexedPrefix_bottom d KS smallRaw suffixS tailS
    emptySource emptyTarget hSource hTarget
  have hL := reindexedPrefix_bottom d KL largeRaw suffixL tailL
    emptySource emptyTarget hSource hTarget
  have hStep : γ ≫ e.hom = α ≫ (Δ).app ⊥ :=
    reindexedCompare_app d hCell c s t hst k KS KL suffixS suffixL tailS tailL
      emptySource emptyTarget hSource hTarget ⊥
  have orig := CellularNestedCompletedFrontDiagrams.compare_bottom d hCell c s t hst k
  apply (cancel_mono e.hom).1
  have leftWord : ((S).isoBot.inv ≫ γ) ≫ e.hom =
      ((S).isoBot.inv ≫ α) ≫ (Δ).app ⊥ :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun m => (S).isoBot.inv ≫ m) hStep).trans (Category.assoc _ _ _).symm)
  exact leftWord.trans ((congrArg (fun m => m ≫ (Δ).app ⊥) hS).trans (orig.trans hL.symm))

end HomotopicalAlgebra.CellularNestedPrependedPrefixDiagrams

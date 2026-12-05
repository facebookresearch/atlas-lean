/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalPrependedClosedPrefix
public import MathlibExt.CategoryTheory.SmallObject.CellularNormalization.ClosedFirstBlockOrder

/-!
# The actual diagram of the prepended closed first block

Only the closed prefix is reindexed, through the original added top. The
resulting functor is exactly the named completed raw diagram, on all objects
and arrows. No reindexing of the suffix or equality of two full normalized
orders is used.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open TransfiniteCompositionOfShape.FrontPrepend

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixDiagram

open CellularOriginalPrependedCutoffCells EffectiveCellularSubcomplexExtension

universe w t v u

variable {L J : Type w} [LinearOrder L] [OrderBot L] [SuccOrder L] [WellFoundedLT L]
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (K : J → OriginalInnerShape.{w})

local instance (j : WithBot J) : LinearOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).linearOrder
local instance (j : WithBot J) : OrderBot (O (L := L) K j) :=
  (shape (R (L := L)) K j).orderBot
local instance (j : WithBot J) : SuccOrder (O (L := L) K j) :=
  (shape (R (L := L)) K j).succOrder
local instance (j : WithBot J) : WellFoundedLT (O (L := L) K j) :=
  (shape (R (L := L)) K j).wellFounded
local instance : SuccOrder (Index (O (L := L) K)) := flatSuccOrder
local instance : WellFoundedLT (Index (O (L := L) K)) := lexWellFounded
local instance : OrderTop (O (L := L) K (⊥ : WithBot J)) :=
  inferInstanceAs (OrderTop (WithTop L))

/-- The original completed shape, including its added top, is exactly the closed prefix order. -/
abbrev closedOrder : Set.Iic (rawCutoff (L := L) K) ≃o WithTop L :=
  ClosedFirstBlock.orderIso (O (L := L) K)

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] in
/-- The order chart puts every complete-block vertex at the literal first outer index. -/
theorem closedOrder_symm_val (j : WithTop L) :
    ((closedOrder (L := L) K).symm j).1 = vertex (⊥ : WithBot J) j := rfl

omit [OrderBot J] [SuccOrder J] [WellFoundedLT J] in
/-- Forgetting the prefix bound is the original first block inclusion. -/
theorem closedOrder_inverse_inclusion :
    (closedOrder (L := L) K).symm.equivalence.functor ⋙
      (Set.initialSegIic (rawCutoff (L := L) K)).monotone.functor =
    blockInclusion (K := O (L := L) K) (⊥ : WithBot J) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  exact Subsingleton.elim _ _

section CastHistory

variable {C : Type u} [Category.{v} C] {I : Type t} {A B : I → C}
  (g : ∀ i, A i ⟶ B i)
  {V : Type w} [LinearOrder V] [OrderBot V] [SuccOrder V] [WellFoundedLT V]
  {S T : C} {p q : S ⟶ T}

private theorem castHistory_diagram (h : p = q)
    (c : RelativeCellComplex.{w} (fun _ : V => g) p) : (castHistory g h c).F = c.F := by
  cases h
  rfl

private theorem castHistory_leg (h : p = q)
    (c : RelativeCellComplex.{w} (fun _ : V => g) p) (j : V) :
    (eqToHom (castHistory_diagram g h c)).app j ≫ c.incl.app j =
      (castHistory g h c).incl.app j := by
  cases h
  exact Category.id_comp _

end CastHistory

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{w} (fun _ : L => d.I.homFamily) f)
  (suffix : TransfiniteCompositionOfShape J e)
  (tail : ∀ j : J, RelativeCellComplex.{w} (fun _ : (K j).carrier => d.I.homFamily)
    (suffix.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local notation "N" => history d.I K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "x" => rawCutoff (L := L) K
local notation "Q" => prefixComplex d N x
local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget

/-- The named closed prefix read on the original completed raw order. -/
abbrev prefixDiagram : WithTop L ⥤ C := (closedOrder (L := L) K).symm.equivalence.functor ⋙ (Q).F

/-- On that order, even the arbitrary transition maps are the supplied completed raw maps. -/
theorem prefixDiagram_eq :
    prefixDiagram K d raw suffix tail emptySource emptyTarget hSource hTarget = (D).F := by
  let closedInclusion := (closedOrder (L := L) K).symm.equivalence.functor ⋙
    (Set.initialSegIic x).monotone.functor
  let histories := innerHistory d.I K raw suffix tail emptySource emptyTarget hSource hTarget
  let outer := append suffix f
  have hFirst : (first d.I.homFamily (R (L := L)) K D suffix).F = (D).F :=
    castHistory_diagram d.I.homFamily (append_first suffix f).symm
      (retarget d.I.homFamily (R (L := L)) D suffix.isoBot.symm)
  have here : closedInclusion ⋙ (N).F =
      blockInclusion (K := O (L := L) K) (⊥ : WithBot J) ⋙ (N).F :=
    congrArg (fun F => F ⋙ (N).F) (closedOrder_inverse_inclusion (L := L) K)
  have inner := block_restriction outer.F
    (innerPresentations (fun _ : WithBot J => d.I.homFamily) outer histories) (⊥ : WithBot J)
  exact here.trans (inner.trans hFirst)

/-- The completed diagram's actual top chart is the already named cutoff isomorphism. -/
theorem prefixDiagram_top_chart :
    (eqToHom (prefixDiagram_eq K d raw suffix tail emptySource emptyTarget hSource hTarget)).app
      (⊤ : WithTop L) =
        (CellularOriginalPrependedClosedPrefix.chart d K raw suffix tail
          emptySource emptyTarget hSource hTarget).hom := by
  let completed := (D)
  let firstBlock := first d.I.homFamily (R (L := L)) K completed suffix
  let retargeted := retarget d.I.homFamily (R (L := L)) completed suffix.isoBot.symm
  let arrowEq := (append_first suffix f).symm
  let changeDiagram := castHistory_diagram d.I.homFamily arrowEq retargeted
  let μ := (eqToHom changeDiagram).app (⊤ : WithTop L)
  have hSame :
      (eqToHom (prefixDiagram_eq K d raw suffix tail emptySource emptyTarget hSource hTarget)).app
        (⊤ : WithTop L) = μ :=
    (eqToHom_app _ _).trans (eqToHom_app changeDiagram _).symm
  let bottomIn := suffix.isoBot.inv
  let bottomOut := suffix.isoBot.hom
  have hLeg := castHistory_leg d.I.homFamily arrowEq retargeted (⊤ : WithTop L)
  change μ ≫ 𝟙 Y ≫ bottomIn = firstBlock.incl.app (⊤ : WithTop L) at hLeg
  have hLeg' := (congrArg (fun m => μ ≫ m) (Category.id_comp bottomIn)).symm.trans hLeg
  have homBack : (μ ≫ bottomIn) ≫ bottomOut = μ :=
    (Category.assoc μ bottomIn bottomOut).trans
      ((congrArg (fun m => μ ≫ m) suffix.isoBot.inv_hom_id).trans (Category.comp_id _))
  exact hSame.trans (homBack.symm.trans (congrArg (fun m => m ≫ bottomOut) hLeg'))

/-- Each actual closed prefix leg gives the original completed cocone leg through the chart. -/
theorem prefixDiagram_leg (j : WithTop L) :
    (Q).incl.app ((closedOrder (L := L) K).symm j) ≫
        (CellularOriginalPrependedClosedPrefix.chart d K raw suffix tail
          emptySource emptyTarget hSource hTarget).hom =
      (eqToHom (prefixDiagram_eq K d raw suffix tail emptySource emptyTarget hSource hTarget)).app
        j ≫ (D).incl.app j := by
  let α := eqToHom (prefixDiagram_eq K d raw suffix tail emptySource emptyTarget hSource hTarget)
  let edge : j ⟶ (⊤ : WithTop L) := homOfLE le_top
  have nat := α.naturality edge
  change (Q).incl.app ((closedOrder (L := L) K).symm j) ≫ α.app (⊤ : WithTop L) =
    α.app j ≫ (D).incl.app j at nat
  exact (congrArg (fun m => (Q).incl.app ((closedOrder (L := L) K).symm j) ≫ m)
    (prefixDiagram_top_chart K d raw suffix tail emptySource emptyTarget
      hSource hTarget)).symm.trans nat

end HomotopicalAlgebra.CellularOriginalClosedPrefixDiagram

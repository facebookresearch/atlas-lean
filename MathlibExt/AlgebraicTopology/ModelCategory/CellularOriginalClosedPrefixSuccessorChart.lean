/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularOriginalClosedPrefixAttachments
public import MathlibExt.CategoryTheory.Limits.OriginalSuccessorReindexing

/-!
# The actual successor arrow of a named closed cellular prefix

The successor on the closed prefix is the successor for its own order.
The chart at its target uses the equality supplied by the original order
isomorphism before applying the equality with the completed raw diagram.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open CategoryTheory.SmallObject CellularNormalization OriginalFrontPrependCellular
open OriginalSuccessorReindexing (step targetCast)

namespace HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments

open CellularOriginalPrependedCutoffCells (O R history rawComplete rawCutoff)
open CellularOriginalClosedPrefixDiagram (closedOrder prefixDiagram_eq)
open EffectiveCellularSubcomplexExtension (prefixComplex)

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {L J : Type w} [LinearOrder L] [OrderBot L] [SuccOrder L] [WellFoundedLT L]
  [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (K : J → OriginalInnerShape.{w})
  {X Y Z : C} {f : X ⟶ Y} {e : Y ⟶ Z}
  (raw : RelativeCellComplex.{w} (fun _ : L => d.I.homFamily) f)
  (suffix : TransfiniteCompositionOfShape J e)
  (tail : ∀ j : J, RelativeCellComplex.{w} (fun _ : (K j).carrier => d.I.homFamily)
    (suffix.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{w + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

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

/-- The named prefix whose shapes and attachment records enter the comparison. -/
abbrev closedPrefix := prefixComplex d
  (history d.I K raw suffix tail emptySource emptyTarget hSource hTarget) (rawCutoff (L := L) K)

local notation "Pfx" => closedPrefix d K raw suffix tail emptySource emptyTarget hSource hTarget
local notation "D" => rawComplete d.I raw emptySource emptyTarget hSource hTarget
local notation "E" => OrderIso.symm (closedOrder (L := L) K)
local notation "hDiag" => prefixDiagram_eq K d raw suffix tail
  emptySource emptyTarget hSource hTarget

/-- Transport the actual prefix successor arrow to the completed raw successor arrow. -/
def prefixSuccessorStepIso (j : WithTop L) :
    Arrow.mk (step (Pfx).F ((E) j)) ≅ Arrow.mk (step (D).F j) :=
  OriginalSuccessorReindexing.successorStepIso E (Pfx).F hDiag j

local notation "α" => prefixSuccessorStepIso d K raw suffix tail
  emptySource emptyTarget hSource hTarget

/-- The source of the successor chart is the actual diagram equality at this vertex. -/
theorem prefixSuccessorStepIso_left (j : WithTop L) :
    ((α) j).hom.left = (eqToHom hDiag).app j := rfl

/-- The target is the actual successor index transport followed by the diagram equality. -/
theorem prefixSuccessorStepIso_right (j : WithTop L) :
    ((α) j).hom.right =
      (Pfx).F.map (targetCast E j) ≫ (eqToHom hDiag).app (Order.succ j) := rfl

end HomotopicalAlgebra.CellularOriginalClosedPrefixAttachments

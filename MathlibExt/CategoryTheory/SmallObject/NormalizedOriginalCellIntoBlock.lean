/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.SmallObject.OriginalOutsideNormalizationReadbacks

/-!
# Original normalized cells into a later stage of the same block

The within-block transition preserves the original inner attachment map at a
specified later stage, including the actual greatest inner vertex when one is
present. This comparison does not use a cocone leg outside the block.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.SmallObject.NormalizedOriginalCellIntoBlock

open CellularNormalization NormalizedOriginalOccurrenceEquiv

universe w w' ν t u v

variable {C : Type u} [Category.{v} C]
  {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
  {K : J → Type w'} [∀ j, LinearOrder (K j)] [∀ j, SuccOrder (K j)]
  [∀ j, OrderBot (K j)] [∀ j, WellFoundedLT (K j)]
  {I : Type t} {A B : I → C} (g : ∀ i, A i ⟶ B i)
  {X Y : C} {f : X ⟶ Y} (outer : TransfiniteCompositionOfShape J f)
  (inner : ∀ j, RelativeCellComplex.{ν} (fun _ : K j => g)
    (outer.F.map (homOfLE (Order.le_succ j))))
  (emptySource emptyTarget : Cofan (fun i : PEmpty.{ν + 1} => (i.elim : C)))
  (hSource : IsColimit emptySource) (hTarget : IsColimit emptyTarget)

local instance : WellFoundedLT (Index K) := lexWellFounded
local instance : SuccOrder (Index K) := flatSuccOrder

local notation "G" => (fun _ : J => g)
local notation "D" => diagram outer.F (innerPresentations G outer inner)
local notation "N" => normalized g outer inner emptySource emptyTarget hSource hTarget

/-- The successor-target transport followed by a same-block map is the original transition. -/
theorem stepIntoBlock (j : J) (k : K j) (hk : ¬ IsMax k)
    (r : K j) (h : Order.succ k ≤ r) (q : Order.succ (vertex j k) ⟶ vertex j r) :
    (innerStepArrowIso G outer inner j k hk).hom.right ≫ (D).map q =
      (inner j).F.map (homOfLE h) := by
  let castTarget := eqToHom (flat_succ_inner (K := K) j k hk).symm
  let innerBound : vertex j k ≤ vertex j (Order.succ k) := Sigma.Lex.right _ _ (Order.le_succ k)
  let flatBound := Order.le_succ (vertex j k)
  let castArrow : Arrow.mk ((inner j).F.map (homOfLE (Order.le_succ k))) =
      Arrow.mk ((D).map (homOfLE innerBound)) :=
    congrArg Arrow.mk (diagram_inner_map outer.F (innerPresentations G outer inner)
      j (Order.le_succ k)).symm
  let targetIso := diagramArrowIso outer (innerPresentations G outer inner)
    innerBound flatBound (flat_succ_inner (K := K) j k hk).symm
  have constantRight : (eqToHom castArrow).right = 𝟙 _ :=
    (Arrow.eqToHom_right castArrow).trans (eqToHom_refl _ _)
  have transport : (innerStepArrowIso G outer inner j k hk).hom.right =
      (D).map castTarget := by
    change (eqToHom castArrow).right ≫ targetIso.hom.right = (D).map castTarget
    exact (congrArg (· ≫ targetIso.hom.right) constantRight).trans (Category.id_comp _)
  let innerArrow := homOfLE (show vertex j (Order.succ k) ≤ vertex j r from
    Sigma.Lex.right _ _ h)
  have hArrow : castTarget ≫ q = innerArrow := Subsingleton.elim _ _
  exact (congrArg (fun m => m ≫ (D).map q) transport).trans
    (((D).map_comp castTarget q).symm.trans
      ((congrArg (D).map hArrow).trans (diagram_inner_map outer.F
        (innerPresentations G outer inner) j h)))

private theorem cellTransport {U V : C} {m : U ⟶ V} (T₁ T₂ : AttachCells.{ν} g m)
    (h : T₁ = T₂) (z : T₂.ι) (p : T₁.π (cast (congrArg AttachCells.ι h).symm z) = T₂.π z) :
    T₁.cell (cast (congrArg AttachCells.ι h).symm z) =
      eqToHom (congrArg B p) ≫ T₂.cell z := by
  cases h
  exact (Category.id_comp _).symm

/-- The occurrence coming from a given inner cell keeps its map into the original block. -/
theorem inverseCellIntoBlock (j : J) (z : (inner j).Cells)
    (r : K j) (h : Order.succ z.j ≤ r) (q : Order.succ (vertex j z.j) ⟶ vertex j r) :
    let a := fromOriginal g outer inner emptySource emptyTarget hSource hTarget ⟨j, z⟩
    let p := OriginalOutsideNormalizationReadbacks.inverse_label g outer inner
      emptySource emptyTarget hSource hTarget ⟨j, z⟩
    ((N).attachCells a.j a.hj).cell a.k ≫ (D).map q =
      eqToHom (congrArg B p) ≫ ((inner j).attachCells z.j z.hj).cell z.k ≫
        (inner j).F.map (homOfLE h) := by
  let a := fromOriginal g outer inner emptySource emptyTarget hSource hTarget ⟨j, z⟩
  let p := OriginalOutsideNormalizationReadbacks.inverse_label g outer inner
    emptySource emptyTarget hSource hTarget ⟨j, z⟩
  let T := (N).attachCells a.j a.hj
  let U := innerAttachment G outer inner j z.j z.hj
  have proof : T = U := CellTrace.normalizedAttachment_inner G outer inner
    emptySource emptyTarget hSource hTarget j z.j a.hj z.hj
  have hCell : T.cell a.k = eqToHom (congrArg B p) ≫ U.cell z.k :=
    cellTransport g T U proof z.k p
  let stored := ((inner j).attachCells z.j z.hj).cell z.k
  let transport := (innerStepArrowIso G outer inner j z.j z.hj).hom.right
  have hStored : U.cell z.k = stored ≫ transport := (Category.assoc _ _ _).symm
  let comparison := eqToHom (congrArg B p)
  let transition := (D).map q
  have hStep := stepIntoBlock g outer inner j z.j z.hj r h q
  change T.cell a.k ≫ transition = comparison ≫ stored ≫ (inner j).F.map (homOfLE h)
  calc
    _ = (comparison ≫ U.cell z.k) ≫ transition := congrArg (· ≫ transition) hCell
    _ = comparison ≫ U.cell z.k ≫ transition := Category.assoc _ _ _
    _ = comparison ≫ (stored ≫ transport) ≫ transition :=
      congrArg (fun m => comparison ≫ m ≫ transition) hStored
    _ = comparison ≫ stored ≫ transport ≫ transition :=
      congrArg (fun m => comparison ≫ m) (Category.assoc _ _ _)
    _ = _ := congrArg (fun m => comparison ≫ stored ≫ m) hStep

end CategoryTheory.SmallObject.NormalizedOriginalCellIntoBlock

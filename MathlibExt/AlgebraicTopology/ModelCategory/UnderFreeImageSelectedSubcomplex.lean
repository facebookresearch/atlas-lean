/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageCellMaps
public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalSubcomplexMaps

/-!
# Selected subcomplexes of the chosen free-image history

The indexed free-image history is read as a history over its exact morphism property. The selected
record keeps the original base subcomplex, its stage comparisons, and its endpoint inclusion.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.UnderFreeImageCellComplex

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- The literal family of free images, not its closure under any categorical operation. -/
abbrev freeFamily (D : C) (P : MorphismProperty C) : MorphismProperty (Under D) :=
  MorphismProperty.ofHoms (fun a : P.toSet => (Under.costar D).map a.1.hom)

/-- The free image of a supplied original label in the required subtype of arrows. -/
abbrev freeLabel (D : C) (P : MorphismProperty C) (a : P.toSet) : (freeFamily D P).toSet :=
  ⟨Arrow.mk ((Under.costar D).map a.1.hom), MorphismProperty.ofHoms.mk a⟩

variable {D : C} {P : MorphismProperty C}

/-- Reread only the label field to work in the literal image morphism property. -/
@[implicit_reducible]
def labelAttachment {U V : Under D} {f : U ⟶ V}
    (a : AttachCells.{w} (fun b : P.toSet => (Under.costar D).map b.1.hom) f) :
    AttachCells.{w} (freeFamily D P).homFamily f where
  ι := a.ι
  π e := freeLabel D P (a.π e)
  cofan₁ := a.cofan₁
  cofan₂ := a.cofan₂
  isColimit₁ := a.isColimit₁
  isColimit₂ := a.isColimit₂
  m := a.m
  hm := a.hm
  g₁ := a.g₁
  g₂ := a.g₂
  isPushout := a.isPushout

variable {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {U V : Under D} {f : U ⟶ V}
  (c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f.right)

/-- The sealed history at the literal image labels, with the same transfinite record and cofans. -/
@[implicit_reducible]
def imageHistory : RelativeCellComplex.{w} (fun _ : O => (freeFamily D P).homFamily) f where
  toTransfiniteCompositionOfShape := (history c).toTransfiniteCompositionOfShape
  attachCells j hj := labelAttachment ((history c).attachCells j hj)

/-- Rereading the labels as arrows does not change the dependent occurrence tuple. -/
def labelCellsEquiv : (history c).Cells ≃ (imageHistory c).Cells where
  toFun a := ⟨a.j, a.hj, a.k⟩
  invFun a := ⟨a.j, a.hj, a.k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The occurrence chart is the sealed chart followed by the literal subtype readback. -/
def imageCellsEquiv : c.Cells ≃ (imageHistory c).Cells :=
  (cellsEquiv c).trans (labelCellsEquiv c)

/-- Every image label reads the actual free map of the same original label. -/
theorem imageCellsEquiv_label (a : c.Cells) :
    (imageCellsEquiv c a).i = freeLabel D P a.i := rfl

private theorem freeLabel_cast {a b : P.toSet} (e : a = b) :
    eqToHom (congrArg (fun k : (freeFamily D P).toSet => k.1.right)
      (congrArg (freeLabel D P) e)) =
      (Under.costar D).map (eqToHom (congrArg (fun k : P.toSet => k.1.right) e)) := by
  subst b
  simp

private theorem counit_square {A B : C} {X Y : Under D} (a : A ⟶ X.right)
    (b : B ⟶ Y.right) (e : A ⟶ B) (l : X ⟶ Y) (h : a ≫ l.right = e ≫ b) :
    ((Under.costar D).map a ≫ (Under.costarAdjForget D).counit.app X) ≫ l =
      (Under.costar D).map e ≫ ((Under.costar D).map b ≫
        (Under.costarAdjForget D).counit.app Y) := by
  let L := Under.costar D
  let ε := (Under.costarAdjForget D).counit
  calc
    _ = L.map a ≫ (ε.app X ≫ l) := Category.assoc _ _ _
    _ = L.map a ≫ (L.map l.right ≫ ε.app Y) :=
      congrArg (fun k => L.map a ≫ k) (ε.naturality l).symm
    _ = (L.map a ≫ L.map l.right) ≫ ε.app Y := (Category.assoc _ _ _).symm
    _ = (L.map e ≫ L.map b) ≫ ε.app Y := congrArg (fun k => k ≫ ε.app Y)
      ((L.map_comp a l.right).symm.trans ((congrArg L.map h).trans (L.map_comp e b)))
    _ = _ := Category.assoc _ _ _

variable {c} (s : CellularSubcomplex c)

/-- Keep the original root, followed by the actual selected base arrow. -/
@[implicit_reducible]
def selectedEndpoint : Under D := Under.mk (U.hom ≫ s.hom)

/-- The original base arrow is the carrier of the selected relative arrow. -/
@[implicit_reducible]
def selectedHom : U ⟶ selectedEndpoint s := Under.homMk s.hom rfl

/-- The original inclusion is under the same fixed root and into the supplied actual target. -/
@[implicit_reducible]
def selectedInclusion : selectedEndpoint s ⟶ V := Under.homMk s.inclusion (by
  change (U.hom ≫ s.hom) ≫ s.inclusion = V.hom
  rw [Category.assoc, s.fac]
  exact Under.w f)

/-- Keep the original comparison at every stage, not just at the endpoint. -/
@[implicit_reducible]
def selectedComparison : (imageHistory (f := selectedHom s) s.complex).F ⟶ (imageHistory c).F where
  app j := Under.homMk (s.comparison.app j) (by
    change (U.hom ≫ s.complex.rootAtStage j) ≫ s.comparison.app j = U.hom ≫ c.rootAtStage j
    rw [Category.assoc, s.rootAtStage_comparison])
  naturality j k a := by
    apply Under.UnderMorphism.ext
    exact s.comparison.naturality a

/-- The selected successor keeps the exact cast from the original dependent codomain label. -/
theorem selectedCell_eq (j : O) (hj : ¬ IsMax j) (k : (s.complex.attachCells j hj).ι) :
    ((imageHistory (f := selectedHom s) s.complex).attachCells j hj).cell k ≫
      (selectedComparison s).app (Order.succ j) =
      eqToHom (congrArg (fun a : (freeFamily D P).toSet => a.1.right)
        (congrArg (freeLabel D P) (s.label_eq j hj k))) ≫
        ((imageHistory c).attachCells j hj).cell (s.cellIndex j hj k) := by
  let a : (history (f := selectedHom s) s.complex).Cells := ⟨j, hj, k⟩
  let b : (history c).Cells := ⟨j, hj, s.cellIndex j hj k⟩
  let X := (history (f := selectedHom s) s.complex).F.obj (Order.succ j)
  let Y := (history c).F.obj (Order.succ j)
  let l : X ⟶ Y := (selectedComparison s).app (Order.succ j)
  let e := s.label_eq j hj k
  let cast : (a.i : P.toSet).1.right ⟶ (b.i : P.toSet).1.right :=
    eqToHom (congrArg (fun a : P.toSet => a.1.right) e)
  let a₀ : (a.i : P.toSet).1.right ⟶ X.right := (s.complex.attachCells j hj).cell k
  let b₀ : (b.i : P.toSet).1.right ⟶ Y.right := (c.attachCells j hj).cell (s.cellIndex j hj k)
  let L := Under.costar D
  let ε := (Under.costarAdjForget D).counit
  change characteristic (f := selectedHom s) s.complex a ≫ l =
    eqToHom (congrArg (fun a : (freeFamily D P).toSet => a.1.right)
      (congrArg (freeLabel D P) e)) ≫ characteristic c b
  have ha : characteristic (f := selectedHom s) s.complex a = L.map a₀ ≫ ε.app X :=
    characteristic_eq (f := selectedHom s) s.complex a
  have hb : characteristic c b = L.map b₀ ≫ ε.app Y := characteristic_eq c b
  have hBase : a₀ ≫ l.right = cast ≫ b₀ := s.cell_eq j hj k
  have hStep : (L.map a₀ ≫ ε.app X) ≫ l = L.map cast ≫ (L.map b₀ ≫ ε.app Y) :=
    counit_square (X := X) (Y := Y) a₀ b₀ cast l hBase
  have hTarget : L.map cast ≫ (L.map b₀ ≫ ε.app Y) = L.map cast ≫ characteristic c b :=
    congrArg (fun k => L.map cast ≫ k) hb.symm
  exact (congrArg (fun k => k ≫ l) ha).trans (hStep.trans (hTarget.trans
    (congrArg (fun k => k ≫ characteristic c b) (freeLabel_cast (D := D) e).symm)))

/-- The supplied selected subcomplex over the exact free-image family, with the same history. -/
@[implicit_reducible]
def selected : CellularSubcomplex (imageHistory c) where
  endpoint := selectedEndpoint s
  hom := selectedHom s
  inclusion := selectedInclusion s
  complex := imageHistory (f := selectedHom s) s.complex
  comparison := selectedComparison s
  comparison_bot := by
    apply Under.UnderMorphism.ext
    exact s.comparison_bot
  comparison_endpoint j := by
    apply Under.UnderMorphism.ext
    exact s.comparison_endpoint j
  cellIndex := s.cellIndex
  label_eq j hj k := congrArg (freeLabel D P) (s.label_eq j hj k)
  cell_eq := selectedCell_eq s

/-- The selected-to-ambient occurrence map commutes with the two whole-history charts. -/
theorem selected_originalCell (a : s.complex.Cells) :
    (selected s).originalCell (imageCellsEquiv (f := selectedHom s) s.complex a) =
      imageCellsEquiv c (s.originalCell a) := rfl

/-- Membership in the relative whole history reads membership in the base whole history. -/
theorem selected_mem_image (a : c.Cells) :
    imageCellsEquiv c a ∈ (selected s).support ↔ a ∈ s.support := by
  rw [CellularSubcomplex.mem_support, CellularSubcomplex.mem_support]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a', rfl⟩ := (imageCellsEquiv (f := selectedHom s) s.complex).surjective b
    exact ⟨a', (imageCellsEquiv c).injective ((selected_originalCell s a').symm.trans hb)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨imageCellsEquiv (f := selectedHom s) s.complex b, selected_originalCell s b⟩

/-- Inverse membership reads the actual base occurrence of an arbitrary relative occurrence. -/
theorem selected_mem_base (b : (imageHistory c).Cells) :
    b ∈ (selected s).support ↔ (imageCellsEquiv c).symm b ∈ s.support := by
  obtain ⟨a, rfl⟩ := (imageCellsEquiv c).surjective b
  rw [Equiv.symm_apply_apply, selected_mem_image]

end HomotopicalAlgebra.UnderFreeImageCellComplex

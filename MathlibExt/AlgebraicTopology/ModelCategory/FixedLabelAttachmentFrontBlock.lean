/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.FixedLabelAttachmentComplement
public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedAttachmentCorner
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularAttachmentRootChange

/-!
# Completing the selected fixed-label cells before attaching the complementary cells

An injective comparison of original attachments can first complete its selected
cells along any map from their endpoint. The new root and endpoint are literal
pushouts. The resulting attachment retains exactly the complementary original
occurrences, their generating arrows, and both original cofan injections.
-/
noncomputable section
@[expose] public section

set_option autoImplicit false
universe u v wK wL wN
open CategoryTheory Limits
namespace HomotopicalAlgebra.FixedLabelAttachments.FrontBlock

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  {K : Type wK} {A B : K → C} (f : ∀ k, A k ⟶ B k)
  {L : K → Type wL} {N : K → Type wN} {X Y D : C}
  (T : Attachment f L X) (U : Attachment f N Y)
  (g : X ⟶ Y) (δ : T.point ⟶ U.point) (index : ∀ k, L k → N k)
  (hIndex : ∀ k, Function.Injective (index k))
  (hBoundary : ∀ k a, T.boundaryAt k a ≫ g = U.boundaryAt k (index k a))
  (hRoot : T.root ≫ δ = g ≫ U.root)
  (hCell : ∀ k a, T.cellAt k a ≫ δ = U.cellAt k (index k a))
  (completion : T.point ⟶ D)

variable [HasCoproduct (fun a : Σ k, Complement.Extra index k => A a.1)]
  [HasCoproduct (fun a : Σ k, Complement.Extra index k => B a.1)]

include hBoundary in
omit [HasCoproduct (fun a : Σ k, Complement.Extra index k => A a.1)]
  [HasCoproduct (fun a : Σ k, Complement.Extra index k => B a.1)] in
theorem selectedBoundary (k : K) (a : L k) :
    (T.cobaseChange g).boundaryAt k a = U.boundaryAt k (index k a) :=
  (T.cobaseChange_boundaryAt g k a).trans (hBoundary k a)

omit [HasCoproduct (fun a : Σ k, Complement.Extra index k => A a.1)]
  [HasCoproduct (fun a : Σ k, Complement.Extra index k => B a.1)] in
theorem selectedRoot :
    (T.cobaseChange g).root ≫
      CompletedAttachmentCorner.corner T.root g δ U.root hRoot = U.root :=
  pushout.inr_desc _ _ _

include hCell in
omit [HasCoproduct (fun a : Σ k, Complement.Extra index k => A a.1)]
  [HasCoproduct (fun a : Σ k, Complement.Extra index k => B a.1)] in
theorem selectedCell (k : K) (a : L k) :
    (T.cobaseChange g).cellAt k a ≫
      CompletedAttachmentCorner.corner T.root g δ U.root hRoot = U.cellAt k (index k a) := by
  calc
    _ = (T.cellAt k a ≫ pushout.inl T.root g) ≫
        CompletedAttachmentCorner.corner T.root g δ U.root hRoot :=
      congrArg (fun q => q ≫ CompletedAttachmentCorner.corner T.root g δ U.root hRoot)
        (T.cobaseChange_cellAt g k a)
    _ = T.cellAt k a ≫ (pushout.inl T.root g ≫
        CompletedAttachmentCorner.corner T.root g δ U.root hRoot) := Category.assoc _ _ _
    _ = T.cellAt k a ≫ δ := by
      unfold CompletedAttachmentCorner.corner
      rw [pushout.inl_desc]
    _ = _ := hCell k a

/-- After changing the root, the comparison attaches exactly its complementary occurrences. -/
def complementaryAttachment :
    Attachment f (Complement.Extra index) (pushout T.root g) :=
  Complement.attachment f (T.cobaseChange g) U
    (CompletedAttachmentCorner.corner T.root g δ U.root hRoot) index hIndex
    (selectedBoundary (f := f) (T := T) (U := U) (g := g) (index := index)
      (hBoundary := hBoundary))
    (selectedRoot (f := f) (T := T) (U := U) (g := g) (δ := δ) (hRoot := hRoot))
    (selectedCell (f := f) (T := T) (U := U) (g := g) (δ := δ) (index := index)
      (hRoot := hRoot) (hCell := hCell))

/-- The completed comparison is an attachment over the literal completed old root. -/
def attachment : Attachment f (Complement.Extra index) (pushout g (T.root ≫ completion)) where
  point := pushout δ completion
  sourceCofan := (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).sourceCofan
  targetCofan := (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).targetCofan
  sourceIsColimit :=
    (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).sourceIsColimit
  targetIsColimit :=
    (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).targetIsColimit
  boundary := (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).boundary ≫
    CompletedAttachmentCorner.oldToFront T.root g completion
  left := (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).left
  left_inj := (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).left_inj
  root := CompletedAttachmentCorner.step T.root g δ U.root hRoot completion
  target := (complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell).target ≫
    pushout.inl δ completion
  isPushout := by
    let V := complementaryAttachment f T U g δ index hIndex hBoundary hRoot hCell
    exact (V.isPushout.flip.paste_vert
      (CompletedAttachmentCorner.isPushout T.root g δ U.root hRoot completion)).flip

/-- Each complementary cell has its original boundary followed by the unchanged new-root leg. -/
theorem boundaryAt (k : K) (a : Complement.Extra index k) :
    (attachment f T U g δ index hIndex hBoundary hRoot hCell completion).boundaryAt k a =
      U.boundaryAt k a.1 ≫ pushout.inl g (T.root ≫ completion) := by
  change Sigma.ι _ ⟨k, a⟩ ≫
    (Complement.boundary (f := f) (T.cobaseChange g) U index ≫
      CompletedAttachmentCorner.oldToFront T.root g completion) = _
  erw [← Category.assoc, Complement.boundary, Sigma.ι_comp_desc, Category.assoc]
  change U.boundaryAt k a.1 ≫
    (pushout.inr T.root g ≫ CompletedAttachmentCorner.oldToFront T.root g completion) = _
  unfold CompletedAttachmentCorner.oldToFront
  rw [pushout.inr_desc]

/-- Each complementary cell has its original target map followed by the endpoint pushout leg. -/
theorem cellAt (k : K) (a : Complement.Extra index k) :
    (attachment f T U g δ index hIndex hBoundary hRoot hCell completion).cellAt k a =
      U.cellAt k a.1 ≫ pushout.inl δ completion := by
  change Sigma.ι _ ⟨k, a⟩ ≫
    (Complement.target (f := f) U index ≫ pushout.inl δ completion) = _
  rw [← Category.assoc, Complement.target, Sigma.ι_comp_desc]

include hCell in
omit [HasCoproduct (fun a : Σ k, Complement.Extra index k => A a.1)]
  [HasCoproduct (fun a : Σ k, Complement.Extra index k => B a.1)] in
/-- Every selected old cell already factors through the same completion endpoint. -/
theorem selectedCell_completion (k : K) (a : L k) :
    U.cellAt k (index k a) ≫ pushout.inl δ completion =
      T.cellAt k a ≫ completion ≫ pushout.inr δ completion := by
  calc
    _ = (T.cellAt k a ≫ δ) ≫ pushout.inl δ completion :=
      congrArg (fun q => q ≫ pushout.inl δ completion) (hCell k a).symm
    _ = T.cellAt k a ≫ (δ ≫ pushout.inl δ completion) := Category.assoc _ _ _
    _ = T.cellAt k a ≫ (completion ≫ pushout.inr δ completion) :=
      congrArg (fun q => T.cellAt k a ≫ q) (pushout.condition (f := δ) (g := completion))

end HomotopicalAlgebra.FixedLabelAttachments.FrontBlock

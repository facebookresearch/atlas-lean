/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.NativeAttachCellsFixedLabels
public import MathlibExt.AlgebraicTopology.ModelCategory.FixedLabelAttachmentFrontBlock
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Completing selected native attachment occurrences

An injective map of whole native occurrences preserves their original labels,
boundaries and cell maps. Its complementary fixed-label fibres are exactly the
remaining raw native occurrences. Completing the selected endpoint constructs
the complementary attachment with its original root and target maps; shrinking
the occurrence type retains the same cells in the original working universe.
-/
noncomputable section
@[expose] public section

set_option autoImplicit false
universe u v w wK
open CategoryTheory Limits
namespace HomotopicalAlgebra.NativeAttachCellsCompletedComparison
open FixedLabelAttachments
open NativeAttachCellsFixedLabels

variable {C : Type u} [Category.{v} C] {K : Type wK} {A B : K → C}
  {g : ∀ k, A k ⟶ B k} {X₀ X₁ Y₀ Y₁ : C} {p : X₀ ⟶ X₁} {q : Y₀ ⟶ Y₁}
  (c : AttachCells.{w} g p) (d : AttachCells.{w} g q)
  (e : c.ι ↪ d.ι) (hlabel : ∀ i, c.π i = d.π (e i))

/-- Each fixed-label fibre map keeps the same original raw occurrence injection. -/
def fibreIndex (k : K) : family c k → family d k :=
  fun i => ⟨e i.1, (hlabel i.1).symm.trans i.2⟩

/-- The original occurrence injection remains injective in every fixed-label fibre. -/
theorem fibreIndex_injective (k : K) : Function.Injective (fibreIndex c d e hlabel k) := by
  intro i j h
  apply Subtype.ext
  exact e.injective (congrArg Subtype.val h)

private theorem cast_comp (H : K → C) (k : K) (i : family c k) :
    eqToHom (congrArg H i.2.symm) ≫ eqToHom (congrArg H (hlabel i.1)) =
      eqToHom (congrArg H (fibreIndex c d e hlabel k i).2.symm) := by
  rw [eqToHom_trans]
  rfl

variable (r : X₀ ⟶ Y₀) (δ : X₁ ⟶ Y₁)
  (hboundary : ∀ i, (c.cofan₁.inj i ≫ c.g₁) ≫ r =
    eqToHom (congrArg A (hlabel i)) ≫ (d.cofan₁.inj (e i) ≫ d.g₁))
  (hroot : p ≫ δ = r ≫ q)
  (hcell : ∀ i, c.cell i ≫ δ = eqToHom (congrArg B (hlabel i)) ≫ d.cell (e i))

include hboundary in
theorem fixedBoundary (k : K) (i : family c k) :
    (fixedAttachment c).boundaryAt k i ≫ r =
      (fixedAttachment d).boundaryAt k (fibreIndex c d e hlabel k i) := by
  calc
    _ = (eqToHom (congrArg A i.2.symm) ≫ (c.cofan₁.inj i.1 ≫ c.g₁)) ≫ r :=
      congrArg (fun t => t ≫ r) (NativeAttachCellsFixedLabels.boundaryAt c k i)
    _ = eqToHom (congrArg A i.2.symm) ≫ ((c.cofan₁.inj i.1 ≫ c.g₁) ≫ r) :=
      Category.assoc _ _ _
    _ = eqToHom (congrArg A i.2.symm) ≫
        (eqToHom (congrArg A (hlabel i.1)) ≫ (d.cofan₁.inj (e i.1) ≫ d.g₁)) :=
      congrArg (fun t => eqToHom (congrArg A i.2.symm) ≫ t) (hboundary i.1)
    _ = (eqToHom (congrArg A i.2.symm) ≫ eqToHom (congrArg A (hlabel i.1))) ≫
        (d.cofan₁.inj (e i.1) ≫ d.g₁) := (Category.assoc _ _ _).symm
    _ = eqToHom (congrArg A (fibreIndex c d e hlabel k i).2.symm) ≫
        (d.cofan₁.inj (e i.1) ≫ d.g₁) :=
      congrArg (fun t => t ≫ (d.cofan₁.inj (e i.1) ≫ d.g₁)) (cast_comp c d e hlabel A k i)
    _ = _ := (NativeAttachCellsFixedLabels.boundaryAt d k (fibreIndex c d e hlabel k i)).symm

include hcell in
theorem fixedCell (k : K) (i : family c k) :
    (fixedAttachment c).cellAt k i ≫ δ =
      (fixedAttachment d).cellAt k (fibreIndex c d e hlabel k i) := by
  let j := fibreIndex c d e hlabel k i
  erw [NativeAttachCellsFixedLabels.cellAt c k i, NativeAttachCellsFixedLabels.cellAt d k j]
  change (eqToHom (congrArg B i.2.symm) ≫ c.cell i.1) ≫ δ =
    eqToHom (congrArg B j.2.symm) ≫ d.cell (e i.1)
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun t => eqToHom (congrArg B i.2.symm) ≫ t) (hcell i.1)).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun t => t ≫ d.cell (e i.1)) (cast_comp c d e hlabel B k i)))

/-- The complementary fibres retain their actual raw native occurrence. -/
def extraOriginal : (Σ k, Complement.Extra (fibreIndex c d e hlabel) k) ↪ d.ι where
  toFun x := (occurrenceEquiv d) ⟨x.1, x.2.1⟩
  inj' := by
    rintro ⟨k, a, ha⟩ ⟨l, b, hb⟩ h
    have h' := (occurrenceEquiv d).injective h
    cases h'
    rfl

/-- Each remaining raw occurrence keeps the same original generating label. -/
theorem extraOriginal_label (x : Σ k, Complement.Extra (fibreIndex c d e hlabel) k) :
    d.π (extraOriginal c d e hlabel x) = x.1 := x.2.1.2

/-- A complementary occurrence is absent from the entire original selected occurrence image. -/
theorem extraOriginal_not_selected (x : Σ k, Complement.Extra (fibreIndex c d e hlabel) k) :
    ¬ ∃ i : c.ι, e i = extraOriginal c d e hlabel x := by
  rintro ⟨i, hi⟩
  have hl : c.π i = x.1 := (hlabel i).trans
    ((congrArg d.π hi).trans (extraOriginal_label c d e hlabel x))
  apply x.2.2
  refine ⟨⟨i, hl⟩, ?_⟩
  apply Subtype.ext
  exact hi

/-- Complementary fibres are exactly the full raw occurrences outside the selected image. -/
def extraEquiv : (Σ k, Complement.Extra (fibreIndex c d e hlabel) k) ≃
    {i : d.ι // ¬ ∃ j : c.ι, e j = i} where
  toFun x := ⟨extraOriginal c d e hlabel x, extraOriginal_not_selected c d e hlabel x⟩
  invFun i := ⟨d.π i.1, ⟨⟨i.1, rfl⟩, by
    rintro ⟨j, hj⟩
    exact i.2 ⟨j.1, congrArg Subtype.val hj⟩⟩⟩
  left_inv x := by
    apply (extraOriginal c d e hlabel).injective
    rfl
  right_inv i := by
    apply Subtype.ext
    rfl

section Completed
variable [HasPushouts C] [HasCoproducts.{w} C] [Small.{w} K]
  {D : C} (completion : X₁ ⟶ D)

omit [HasPushouts C] in
abbrev extraCoproducts :
    HasColimitsOfShape (Discrete (Σ k, Complement.Extra (fibreIndex c d e hlabel) k)) C :=
  hasCoproductsOfShape_of_small.{w}
    (C := C) (β := Σ k, Complement.Extra (fibreIndex c d e hlabel) k)

/-- The actual completed native comparison retains precisely its complementary original cells. -/
def completedFixed : Attachment g (Complement.Extra (fibreIndex c d e hlabel))
    (pushout r (p ≫ completion)) :=
  letI := extraCoproducts c d e hlabel
  FrontBlock.attachment g (fixedAttachment c) (fixedAttachment d) r δ (fibreIndex c d e hlabel)
    (fibreIndex_injective c d e hlabel) (fixedBoundary c d e hlabel r hboundary) hroot
    (fixedCell c d e hlabel δ hcell) completion

/-- The completed comparison is a native batch in the unchanged original working universe. -/
def completedBatch : AttachCells.{w} g
    (completedFixed c d e hlabel r δ hboundary hroot hcell completion).root :=
  smallNative (completedFixed c d e hlabel r δ hboundary hroot hcell completion)

/-- Every completed cell is the whole original raw target map with its explicit label cast. -/
theorem completedCell (k : K) (i : Complement.Extra (fibreIndex c d e hlabel) k) :
    (completedFixed c d e hlabel r δ hboundary hroot hcell completion).cellAt k i =
      (eqToHom (congrArg B i.1.2.symm) ≫ d.cell i.1.1) ≫ pushout.inl δ completion := by
  let _ : HasColimitsOfShape
      (Discrete (Σ k, Complement.Extra (fibreIndex c d e hlabel) k)) C :=
    extraCoproducts c d e hlabel
  change (FrontBlock.attachment g (fixedAttachment c) (fixedAttachment d) r δ
    (fibreIndex c d e hlabel) (fibreIndex_injective c d e hlabel)
    (fixedBoundary c d e hlabel r hboundary) hroot (fixedCell c d e hlabel δ hcell)
    completion).cellAt k i = _
  erw [FrontBlock.cellAt, NativeAttachCellsFixedLabels.cellAt]
  rfl

/-- Every completed boundary is the whole original raw source map with its explicit label cast. -/
theorem completedBoundary (k : K) (i : Complement.Extra (fibreIndex c d e hlabel) k) :
    (completedFixed c d e hlabel r δ hboundary hroot hcell completion).boundaryAt k i =
      (eqToHom (congrArg A i.1.2.symm) ≫ (d.cofan₁.inj i.1.1 ≫ d.g₁)) ≫
        pushout.inl r (p ≫ completion) := by
  let _ : HasColimitsOfShape
      (Discrete (Σ k, Complement.Extra (fibreIndex c d e hlabel) k)) C :=
    extraCoproducts c d e hlabel
  change (FrontBlock.attachment g (fixedAttachment c) (fixedAttachment d) r δ
    (fibreIndex c d e hlabel) (fibreIndex_injective c d e hlabel)
    (fixedBoundary c d e hlabel r hboundary) hroot (fixedCell c d e hlabel δ hcell)
    completion).boundaryAt k i = _
  erw [FrontBlock.boundaryAt, NativeAttachCellsFixedLabels.boundaryAt]
  rfl

end Completed
end HomotopicalAlgebra.NativeAttachCellsCompletedComparison

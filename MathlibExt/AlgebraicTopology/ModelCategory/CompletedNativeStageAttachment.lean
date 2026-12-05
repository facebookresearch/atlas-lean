/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.NativeAttachCellsCompletedComparison
public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonStepTransport

/-!
# Original native cells in the exact completed stage map

The original two attachment batches and their whole occurrence injection
construct the native cells of the literal completed diagram map. The source
transport uses the actual completion cocone; the target transport is the
identity, so each raw cell map and original generating label is retained.
-/
noncomputable section
@[expose] public section

set_option autoImplicit false
universe u v w wK uJ vJ
open CategoryTheory Limits
namespace HomotopicalAlgebra.CompletedNativeStageAttachment
open NativeAttachCellsCompletedComparison

variable {C : Type u} [Category.{v} C] [HasPushouts C]
  [HasCoproducts.{w} C] {K : Type wK} [Small.{w} K]
  {A B : K → C} (g : ∀ k, A k ⟶ B k)
  {J : Type uJ} [Category.{vJ} J] {F G : J ⥤ C} (α : F ⟶ G) (d : Cocone F)
  {i j : J} (f : i ⟶ j)
  (old : AttachCells.{w} g (F.map f)) (large : AttachCells.{w} g (G.map f))
  (e : old.ι ↪ large.ι) (hlabel : ∀ k, old.π k = large.π (e k))
  (hboundary : ∀ k, (old.cofan₁.inj k ≫ old.g₁) ≫ α.app i =
    eqToHom (congrArg A (hlabel k)) ≫ (large.cofan₁.inj (e k) ≫ large.g₁))
  (hcell : ∀ k, old.cell k ≫ α.app j =
    eqToHom (congrArg B (hlabel k)) ≫ large.cell (e k))

abbrev beforeTransport : AttachCells.{w} g
    (completedFixed old large e hlabel (α.app i) (α.app j) hboundary
      (α.naturality f) hcell (d.ι.app j)).root :=
  completedBatch old large e hlabel (α.app i) (α.app j) hboundary
    (α.naturality f) hcell (d.ι.app j)

/-- The literal completed stage map attaches exactly the complementary original raw cells. -/
def attachment : AttachCells.{w} g ((CompletedComparisonDiagram.diagram α d).map f) :=
  (beforeTransport g α d f old large e hlabel hboundary hcell).ofArrowIso
    (CompletedComparisonStepTransport.arrowIso α d f)

/-- The occurrence type is unchanged by the exact successor source transport. -/
theorem occurrences : (attachment g α d f old large e hlabel hboundary hcell).ι =
    (beforeTransport g α d f old large e hlabel hboundary hcell).ι := rfl

/-- Every transported occurrence keeps its original generating label. -/
theorem label (k : (beforeTransport g α d f old large e hlabel hboundary hcell).ι) :
    (attachment g α d f old large e hlabel hboundary hcell).π k =
      (beforeTransport g α d f old large e hlabel hboundary hcell).π k := rfl

/-- The identity target transport retains each whole original complementary cell map. -/
theorem cell (k : (beforeTransport g α d f old large e hlabel hboundary hcell).ι) :
    (attachment g α d f old large e hlabel hboundary hcell).cell k =
      (beforeTransport g α d f old large e hlabel hboundary hcell).cell k := by
  change (beforeTransport g α d f old large e hlabel hboundary hcell).cofan₂.inj k ≫
    ((beforeTransport g α d f old large e hlabel hboundary hcell).g₂ ≫ 𝟙 _) =
      (beforeTransport g α d f old large e hlabel hboundary hcell).cofan₂.inj k ≫
        (beforeTransport g α d f old large e hlabel hboundary hcell).g₂
  rw [Category.comp_id]

omit [HasPushouts C] [HasCoproducts.{w} C] [Small.{w} K] in
abbrev extraFamily := Σ k, FixedLabelAttachments.Complement.Extra
  (fibreIndex old large e hlabel) k

/-- The completed native occurrences embed in the entire original raw occurrence family. -/
def rawEmbedding : (attachment g α d f old large e hlabel hboundary hcell).ι ↪ large.ι where
  toFun k := extraOriginal old large e hlabel
    ((equivShrink.{w} (extraFamily g f old large e hlabel)).symm k)
  inj' := (extraOriginal old large e hlabel).injective.comp
    (equivShrink.{w} (extraFamily g f old large e hlabel)).symm.injective

/-- The raw occurrence embedding keeps the complete original generating label. -/
theorem label_raw (k : (attachment g α d f old large e hlabel hboundary hcell).ι) :
    large.π (rawEmbedding g α d f old large e hlabel hboundary hcell k) =
      (attachment g α d f old large e hlabel hboundary hcell).π k := by
  change large.π (extraOriginal old large e hlabel
    ((equivShrink.{w} (extraFamily g f old large e hlabel)).symm k)) =
      ((equivShrink.{w} (extraFamily g f old large e hlabel)).symm k).1
  exact extraOriginal_label old large e hlabel _

/-- The embedded whole raw occurrence is genuinely outside the selected original image. -/
theorem raw_not_selected (k : (attachment g α d f old large e hlabel hboundary hcell).ι) :
    ¬ ∃ a : old.ι, e a = rawEmbedding g α d f old large e hlabel hboundary hcell k :=
  extraOriginal_not_selected old large e hlabel _

/-- The transported cell map is its whole original raw map with the exact original label cast. -/
theorem cell_raw (k : (attachment g α d f old large e hlabel hboundary hcell).ι) :
    (attachment g α d f old large e hlabel hboundary hcell).cell k =
      eqToHom (congrArg B (label_raw g α d f old large e hlabel hboundary hcell k).symm) ≫
        (large.cell (rawEmbedding g α d f old large e hlabel hboundary hcell k) ≫
          pushout.inl (α.app j) (d.ι.app j)) := by
  let x := (equivShrink.{w} (extraFamily g f old large e hlabel)).symm k
  have hcast :
      (eqToHom (congrArg B x.2.1.2.symm) :
        B ((attachment g α d f old large e hlabel hboundary hcell).π k) ⟶
          B (large.π (rawEmbedding g α d f old large e hlabel hboundary hcell k))) =
        eqToHom (congrArg B (label_raw g α d f old large e hlabel hboundary hcell k).symm) :=
    rfl
  let targetLeg : G.obj j ⟶ pushout (α.app j) (d.ι.app j) := pushout.inl _ _
  let rawCell := large.cell (rawEmbedding g α d f old large e hlabel hboundary hcell k)
  have hTransport := cell g α d f old large e hlabel hboundary hcell k
  have hNative : (beforeTransport g α d f old large e hlabel hboundary hcell).cell k =
      (eqToHom (congrArg B x.2.1.2.symm) ≫ rawCell) ≫ targetLeg :=
    completedCell old large e hlabel (α.app i) (α.app j) hboundary
      (α.naturality f) hcell (d.ι.app j) x.1 x.2
  exact hTransport.trans (hNative.trans ((Category.assoc _ _ _).trans
    (congrArg (fun castMap => castMap ≫ rawCell ≫ targetLeg) hcast)))

end HomotopicalAlgebra.CompletedNativeStageAttachment

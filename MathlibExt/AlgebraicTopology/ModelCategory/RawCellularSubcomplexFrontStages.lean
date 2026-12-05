/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedNativeStageAttachment
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalCellCofibrationHistory

/-!
# The raw original I-cells after completing an original subcomplex

The literal subcomplex comparison supplies the original occurrence injection,
label equality and whole cell-map equation. Cancellation against the actual
monic ambient I-stage map earns the boundary equation. Thus each completed
stage attaches precisely the remaining original I-occurrences, with their
unchanged generating labels and codomain maps.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v w t
open CategoryTheory Limits SmallObject
namespace HomotopicalAlgebra.RawCellularSubcomplexFrontStages

section NativeEquations
variable {C : Type u} [Category.{v} C] {K : Type t} {A B : K → C}
  {g : ∀ k, A k ⟶ B k} {X Y : C} {p : X ⟶ Y}

private theorem nativeSquare (a : AttachCells.{w} g p) (i : a.ι) :
    (a.cofan₁.inj i ≫ a.g₁) ≫ p = g (a.π i) ≫ a.cell i := by
  calc
    _ = a.cofan₁.inj i ≫ (a.g₁ ≫ p) := Category.assoc _ _ _
    _ = a.cofan₁.inj i ≫ (a.m ≫ a.g₂) :=
      congrArg (fun k => a.cofan₁.inj i ≫ k) a.isPushout.w
    _ = (a.cofan₁.inj i ≫ a.m) ≫ a.g₂ := (Category.assoc _ _ _).symm
    _ = (g (a.π i) ≫ a.cofan₂.inj i) ≫ a.g₂ := congrArg (fun k => k ≫ a.g₂) (a.hm i)
    _ = _ := Category.assoc _ _ _

private theorem generatorTransport (g : ∀ k, A k ⟶ B k) {i j : K} (h : i = j) :
    g i ≫ eqToHom (congrArg B h) = eqToHom (congrArg A h) ≫ g j := by
  cases h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

end NativeEquations

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (seed : CellularSubcomplex c)

/-- The completion retains the entire original subcomplex endpoint cocone. -/
def completionCocone {D : C} (completion : seed.endpoint ⟶ D) : Cocone seed.complex.F where
  pt := D
  ι := seed.complex.incl ≫ (Functor.const O).map completion

/-- The completed diagram uses the literal raw subcomplex comparison at every original stage. -/
def completed {D : C} (completion : seed.endpoint ⟶ D) : O ⥤ C :=
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  CompletedComparisonDiagram.diagram seed.comparison
    (completionCocone (d := d) (c := c) (seed := seed) completion)

variable (heff : EffectiveCofibrations C)

include heff in
/-- The actual monic ambient I-step earns the complete original boundary comparison equation. -/
theorem boundary (j : O) (hj : ¬ IsMax j) (i : (seed.complex.attachCells j hj).ι) :
    ((seed.complex.attachCells j hj).cofan₁.inj i ≫
      (seed.complex.attachCells j hj).g₁) ≫ seed.comparison.app j =
        eqToHom (congrArg (fun k : d.I.toSet => k.1.left) (seed.label_eq j hj i)) ≫
          ((c.attachCells j hj).cofan₁.inj (seed.cellIndex j hj i) ≫
            (c.attachCells j hj).g₁) := by
  let u : j ⟶ Order.succ j := homOfLE (Order.le_succ j)
  let _ : Mono (c.F.map u) := OriginalCellCofibrationHistory.map_mono d c heff u
  apply (cancel_mono (c.F.map u)).mp
  calc
    _ = ((seed.complex.attachCells j hj).cofan₁.inj i ≫
        (seed.complex.attachCells j hj).g₁) ≫ (seed.comparison.app j ≫ c.F.map u) :=
      Category.assoc _ _ _
    _ = ((seed.complex.attachCells j hj).cofan₁.inj i ≫
        (seed.complex.attachCells j hj).g₁) ≫
          (seed.complex.F.map u ≫ seed.comparison.app (Order.succ j)) :=
      congrArg (fun k => ((seed.complex.attachCells j hj).cofan₁.inj i ≫
        (seed.complex.attachCells j hj).g₁) ≫ k) (seed.comparison.naturality u).symm
    _ = (((seed.complex.attachCells j hj).cofan₁.inj i ≫
        (seed.complex.attachCells j hj).g₁) ≫ seed.complex.F.map u) ≫
          seed.comparison.app (Order.succ j) := (Category.assoc _ _ _).symm
    _ = (d.I.homFamily ((seed.complex.attachCells j hj).π i) ≫
        (seed.complex.attachCells j hj).cell i) ≫ seed.comparison.app (Order.succ j) :=
      congrArg (fun k => k ≫ seed.comparison.app (Order.succ j))
        (nativeSquare (seed.complex.attachCells j hj) i)
    _ = d.I.homFamily ((seed.complex.attachCells j hj).π i) ≫
        ((seed.complex.attachCells j hj).cell i ≫ seed.comparison.app (Order.succ j)) :=
      Category.assoc _ _ _
    _ = d.I.homFamily ((seed.complex.attachCells j hj).π i) ≫
        (eqToHom (congrArg (fun k : d.I.toSet => k.1.right) (seed.label_eq j hj i)) ≫
          (c.attachCells j hj).cell (seed.cellIndex j hj i)) :=
      congrArg (fun k => d.I.homFamily ((seed.complex.attachCells j hj).π i) ≫ k)
        (seed.cell_eq j hj i)
    _ = (d.I.homFamily ((seed.complex.attachCells j hj).π i) ≫
        eqToHom (congrArg (fun k : d.I.toSet => k.1.right) (seed.label_eq j hj i))) ≫
          (c.attachCells j hj).cell (seed.cellIndex j hj i) := (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg (fun k : d.I.toSet => k.1.left) (seed.label_eq j hj i)) ≫
        d.I.homFamily ((c.attachCells j hj).π (seed.cellIndex j hj i))) ≫
          (c.attachCells j hj).cell (seed.cellIndex j hj i) :=
      congrArg (fun k => k ≫ (c.attachCells j hj).cell (seed.cellIndex j hj i))
        (generatorTransport d.I.homFamily (seed.label_eq j hj i))
    _ = eqToHom (congrArg (fun k : d.I.toSet => k.1.left) (seed.label_eq j hj i)) ≫
        (d.I.homFamily ((c.attachCells j hj).π (seed.cellIndex j hj i)) ≫
          (c.attachCells j hj).cell (seed.cellIndex j hj i)) := Category.assoc _ _ _
    _ = eqToHom (congrArg (fun k : d.I.toSet => k.1.left) (seed.label_eq j hj i)) ≫
        (((c.attachCells j hj).cofan₁.inj (seed.cellIndex j hj i) ≫
          (c.attachCells j hj).g₁) ≫ c.F.map u) :=
      congrArg (fun k =>
        eqToHom (congrArg (fun k : d.I.toSet => k.1.left) (seed.label_eq j hj i)) ≫ k)
        (nativeSquare (c.attachCells j hj) (seed.cellIndex j hj i)).symm
    _ = _ := (Category.assoc _ _ _).symm

/-- Each exact completed raw step is the native batch of complementary original I-occurrences. -/
def attachment {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j) :
    AttachCells.{w} d.I.homFamily
      ((completed d c seed completion).map (homOfLE (Order.le_succ j))) := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let _ : HasCoproducts.{w} C := SmallObject.hasCoproducts d.I κ
  let _ : d.I.IsSmall.{w} := SmallObject.isSmall d.I κ
  let _ : Small.{w} d.I.toSet := inferInstance
  exact CompletedNativeStageAttachment.attachment d.I.homFamily seed.comparison
    (completionCocone (d := d) (c := c) (seed := seed) completion)
    (homOfLE (Order.le_succ j))
    (seed.complex.attachCells j hj) (c.attachCells j hj) (seed.cellIndex j hj)
    (seed.label_eq j hj) (boundary d c seed heff j hj) (seed.cell_eq j hj)

/-- The new-stage occurrences embed in the entire actual raw ambient I-cofan. -/
def rawEmbedding {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j) :
    (attachment d c seed heff completion j hj).ι ↪ (c.attachCells j hj).ι := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let _ : HasCoproducts.{w} C := SmallObject.hasCoproducts d.I κ
  let _ : d.I.IsSmall.{w} := SmallObject.isSmall d.I κ
  let _ : Small.{w} d.I.toSet := inferInstance
  exact CompletedNativeStageAttachment.rawEmbedding d.I.homFamily seed.comparison
    (completionCocone (d := d) (c := c) (seed := seed) completion)
    (homOfLE (Order.le_succ j))
    (seed.complex.attachCells j hj) (c.attachCells j hj) (seed.cellIndex j hj)
    (seed.label_eq j hj) (boundary d c seed heff j hj) (seed.cell_eq j hj)

/-- The new native occurrences are exactly the entire raw ambient cofan outside the seed image. -/
def rawEquiv {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j) :
    (attachment d c seed heff completion j hj).ι ≃
      {k : (c.attachCells j hj).ι //
        ¬ ∃ a : (seed.complex.attachCells j hj).ι, seed.cellIndex j hj a = k} := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let _ : HasCoproducts.{w} C := SmallObject.hasCoproducts d.I κ
  let _ : d.I.IsSmall.{w} := SmallObject.isSmall d.I κ
  let _ : Small.{w} d.I.toSet := inferInstance
  let E := Σ k, FixedLabelAttachments.Complement.Extra
    (NativeAttachCellsCompletedComparison.fibreIndex (seed.complex.attachCells j hj)
      (c.attachCells j hj) (seed.cellIndex j hj) (seed.label_eq j hj)) k
  exact (equivShrink.{w} E).symm.trans
    (NativeAttachCellsCompletedComparison.extraEquiv (seed.complex.attachCells j hj)
      (c.attachCells j hj) (seed.cellIndex j hj) (seed.label_eq j hj))

/-- The occurrence equivalence uses the original whole raw occurrence embedding. -/
theorem rawEquiv_val {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j)
    (k : (attachment d c seed heff completion j hj).ι) :
    (rawEquiv d c seed heff completion j hj k).1 =
      rawEmbedding d c seed heff completion j hj k := rfl

/-- Every remaining raw occurrence is recovered exactly by the inverse occurrence equivalence. -/
theorem rawEquiv_symm {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j)
    (k : {k : (c.attachCells j hj).ι //
      ¬ ∃ a : (seed.complex.attachCells j hj).ι, seed.cellIndex j hj a = k}) :
    rawEmbedding d c seed heff completion j hj
      ((rawEquiv d c seed heff completion j hj).symm k) = k.1 :=
  (rawEquiv_val d c seed heff completion j hj _).symm.trans
    (congrArg Subtype.val ((rawEquiv d c seed heff completion j hj).apply_symm_apply k))

/-- The completed occurrence retains the exact original I-label of its raw ambient image. -/
theorem label {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j)
    (k : (attachment d c seed heff completion j hj).ι) :
    (attachment d c seed heff completion j hj).π k =
      (c.attachCells j hj).π (rawEmbedding d c seed heff completion j hj k) := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let _ : HasCoproducts.{w} C := SmallObject.hasCoproducts d.I κ
  let _ : d.I.IsSmall.{w} := SmallObject.isSmall d.I κ
  let _ : Small.{w} d.I.toSet := inferInstance
  exact (CompletedNativeStageAttachment.label_raw d.I.homFamily seed.comparison
    (completionCocone (d := d) (c := c) (seed := seed) completion)
    (homOfLE (Order.le_succ j)) (seed.complex.attachCells j hj) (c.attachCells j hj)
    (seed.cellIndex j hj) (seed.label_eq j hj) (boundary d c seed heff j hj)
    (seed.cell_eq j hj) k).symm

/-- The completed occurrence retains its whole raw ambient cell map with the exact I-label cast. -/
theorem cell {D : C} (completion : seed.endpoint ⟶ D) (j : O) (hj : ¬ IsMax j)
    (k : (attachment d c seed heff completion j hj).ι) :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    (attachment d c seed heff completion j hj).cell k =
      eqToHom (congrArg (fun a : d.I.toSet => a.1.right)
        (label d c seed heff completion j hj k)) ≫
          ((c.attachCells j hj).cell (rawEmbedding d c seed heff completion j hj k) ≫
            pushout.inl (seed.comparison.app (Order.succ j))
              ((completionCocone (d := d) (c := c) (seed := seed) completion).ι.app
                (Order.succ j))) := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let _ : HasCoproducts.{w} C := SmallObject.hasCoproducts d.I κ
  let _ : d.I.IsSmall.{w} := SmallObject.isSmall d.I κ
  let _ : Small.{w} d.I.toSet := inferInstance
  exact CompletedNativeStageAttachment.cell_raw d.I.homFamily seed.comparison
    (completionCocone (d := d) (c := c) (seed := seed) completion)
    (homOfLE (Order.le_succ j)) (seed.complex.attachCells j hj) (c.attachCells j hj)
    (seed.cellIndex j hj) (seed.label_eq j hj) (boundary d c seed heff j hj)
    (seed.cell_eq j hj) k

end HomotopicalAlgebra.RawCellularSubcomplexFrontStages

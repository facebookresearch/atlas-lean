/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.RawCellularSubcomplexFrontStages
public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexContainment
public import MathlibExt.AlgebraicTopology.ModelCategory.CompletedComparisonContinuity

/-!
# The relative-I front history of an original subcomplex completion

Completing the original subcomplex endpoint first leaves exactly the raw
ambient I-occurrences outside that subcomplex. The history keeps the original
ordinal and I-family. Its root is the completion endpoint and its target is
the literal pushout of the original subcomplex inclusion and completion map.
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
universe u v w
open CategoryTheory Limits SmallObject
namespace HomotopicalAlgebra.RawCellularSubcomplexFrontComplex

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (seed : CellularSubcomplex c) (heff : EffectiveCofibrations C)
  {D : C} (completion : seed.endpoint ⟶ D)

abbrev ambientCocone := Cocone.mk Y c.incl
abbrev completionCocone :=
  RawCellularSubcomplexFrontStages.completionCocone (d := d) (c := c) (seed := seed) completion

section Construction
variable [HasPushouts C]

abbrev diagram := CompletedComparisonDiagram.diagram seed.comparison
  (completionCocone d c seed completion)
abbrev globalCocone := CompletedComparisonDiagram.cocone (α := seed.comparison)
  (d := completionCocone d c seed completion)
  (a := Cocone.mk seed.endpoint seed.complex.incl) (ha := seed.complex.isColimit)
  (b := ambientCocone (d := d) c)
omit [HasPushouts C] in
abbrev inducedComparison := CompletedComparisonDiagram.comparison (α := seed.comparison)
  (a := Cocone.mk seed.endpoint seed.complex.incl)
  (ha := seed.complex.isColimit) (b := ambientCocone (d := d) c)
omit [HasPushouts C] in
abbrev inducedCompletion := CompletedComparisonDiagram.completion
  (d := completionCocone d c seed completion)
  (a := Cocone.mk seed.endpoint seed.complex.incl) (ha := seed.complex.isColimit)

omit [HasPushouts C] in
theorem comparison_eq : inducedComparison d c seed = seed.inclusion := by
  apply seed.complex.isColimit.hom_ext
  intro j
  have h : seed.complex.incl.app j ≫ inducedComparison d c seed =
      seed.comparison.app j ≫ c.incl.app j := seed.complex.isColimit.fac _ j
  exact h.trans (seed.comparison_endpoint j).symm

omit [HasPushouts C] in
theorem completion_eq : inducedCompletion d c seed completion = completion := by
  apply seed.complex.isColimit.hom_ext
  intro j
  exact seed.complex.isColimit.fac _ j

def targetMap : (globalCocone d c seed completion).pt ⟶
    pushout seed.inclusion completion :=
  pushout.map (inducedComparison d c seed) (inducedCompletion d c seed completion)
    seed.inclusion completion (𝟙 _) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans ((comparison_eq d c seed).trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans ((completion_eq d c seed completion).trans
      (Category.id_comp _).symm))

def targetIso : (globalCocone d c seed completion).pt ≅
    pushout seed.inclusion completion :=
  by
    have hIso : IsIso (targetMap d c seed completion) := by
      unfold targetMap
      exact @pushout.map_isIso C _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ _ _
        (Iso.refl Y).isIso_hom (Iso.refl D).isIso_hom (Iso.refl seed.endpoint).isIso_hom
    exact @asIso C _ _ _ (targetMap d c seed completion) hIso

theorem target_inr :
    pushout.inr (inducedComparison d c seed) (inducedCompletion d c seed completion) ≫
      (targetIso d c seed completion).hom = pushout.inr seed.inclusion completion := by
  change pushout.inr _ _ ≫ targetMap d c seed completion = _
  unfold targetMap
  exact (pushout.inr_desc _ _ _).trans (Category.id_comp _)

theorem target_inl :
    pushout.inl (inducedComparison d c seed) (inducedCompletion d c seed completion) ≫
      (targetIso d c seed completion).hom = pushout.inl seed.inclusion completion := by
  change pushout.inl _ _ ≫ targetMap d c seed completion = _
  unfold targetMap
  exact (pushout.inl_desc _ _ _).trans (Category.id_comp _)

def endpoint : Cocone (diagram d c seed completion) where
  pt := pushout seed.inclusion completion
  ι := (globalCocone d c seed completion).ι ≫ (Functor.const O).map
    (targetIso d c seed completion).hom

def globalIsColimit : IsColimit (globalCocone d c seed completion) :=
  CompletedComparisonDiagram.isColimit seed.comparison
    (completionCocone d c seed completion) (Cocone.mk seed.endpoint seed.complex.incl)
    seed.complex.isColimit (ambientCocone (d := d) c) c.isColimit
    ⊥ (fun j => homOfLE (bot_le : (⊥ : O) ≤ j))

def endpointIsColimit : IsColimit (endpoint d c seed completion) :=
  IsColimit.ofIsoColimit (globalIsColimit d c seed completion)
    (Cocone.ext (targetIso d c seed completion) (fun _ => rfl))

omit [HasPushouts C] in
def originalBotIso : seed.complex.F.obj ⊥ ≅ c.F.obj ⊥ :=
  seed.complex.isoBot ≪≫ c.isoBot.symm

omit [HasPushouts C] in
theorem comparison_bot :
    seed.comparison.app ⊥ = (originalBotIso (d := d) c seed).hom := by
  apply (cancel_epi seed.complex.isoBot.inv).mp
  rw [seed.comparison_bot]
  change c.isoBot.inv = seed.complex.isoBot.inv ≫ (seed.complex.isoBot.hom ≫ c.isoBot.inv)
  rw [← Category.assoc, seed.complex.isoBot.inv_hom_id, Category.id_comp]

def bottomIso : (diagram d c seed completion).obj ⊥ ≅ D := by
  let _ : IsIso (seed.comparison.app ⊥) := by
    rw [comparison_bot]
    infer_instance
  exact (asIso (pushout.inr (seed.comparison.app ⊥)
    ((completionCocone d c seed completion).ι.app ⊥))).symm

theorem bottom_inv : (bottomIso d c seed completion).inv =
    pushout.inr (seed.comparison.app ⊥) ((completionCocone d c seed completion).ι.app ⊥) := rfl

theorem root_fac :
    (bottomIso d c seed completion).inv ≫ (endpoint d c seed completion).ι.app ⊥ =
      pushout.inr seed.inclusion completion := by
  have h : pushout.inr (seed.comparison.app ⊥)
      ((completionCocone d c seed completion).ι.app ⊥) ≫
        (globalCocone d c seed completion).ι.app ⊥ =
          pushout.inr (inducedComparison d c seed) (inducedCompletion d c seed completion) :=
    pushout.inr_desc _ _ _
  change (bottomIso d c seed completion).inv ≫
    ((globalCocone d c seed completion).ι.app ⊥ ≫ (targetIso d c seed completion).hom) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun q => q ≫ (targetIso d c seed completion).hom) h).trans
      (target_inr d c seed completion))

theorem endpoint_inl (j : O) :
    pushout.inl (seed.comparison.app j) ((completionCocone d c seed completion).ι.app j) ≫
      (endpoint d c seed completion).ι.app j = c.incl.app j ≫
        pushout.inl seed.inclusion completion := by
  have h : pushout.inl (seed.comparison.app j)
      ((completionCocone d c seed completion).ι.app j) ≫
        (globalCocone d c seed completion).ι.app j = c.incl.app j ≫
          pushout.inl (inducedComparison d c seed) (inducedCompletion d c seed completion) :=
    pushout.inl_desc _ _ _
  change pushout.inl _ _ ≫
    ((globalCocone d c seed completion).ι.app j ≫ (targetIso d c seed completion).hom) = _
  erw [← Category.assoc, h, Category.assoc, target_inl]

def constructed : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily)
    (pushout.inr seed.inclusion completion) where
  F := diagram d c seed completion
  isoBot := bottomIso d c seed completion
  isWellOrderContinuous := by
    let _ : seed.complex.F.IsWellOrderContinuous := seed.complex.isWellOrderContinuous
    let _ : c.F.IsWellOrderContinuous := c.isWellOrderContinuous
    exact CompletedComparisonContinuity.wellOrderContinuous seed.comparison
      (completionCocone d c seed completion)
  incl := (endpoint d c seed completion).ι
  isColimit := endpointIsColimit d c seed completion
  fac := root_fac d c seed completion
  attachCells j hj := RawCellularSubcomplexFrontStages.attachment d c seed heff completion j hj

end Construction

/-- The literal raw relative-I front is constructed from the original source factories and cells. -/
def front :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    RelativeCellComplex.{w} (fun _ : O => d.I.homFamily)
      (pushout.inr seed.inclusion completion) := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  exact constructed d c seed heff completion

/-- Every front occurrence embeds at its same original stage in the full raw ambient I-history. -/
def rawEmbedding : (front d c seed heff completion).Cells ↪ c.Cells := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  refine
    { toFun := fun a =>
        { j := a.j
          hj := a.hj
          k := RawCellularSubcomplexFrontStages.rawEmbedding d c seed heff completion a.j a.hj a.k }
      inj' := ?_ }
  rintro ⟨j, hj, k⟩ ⟨l, hl, m⟩ h
  have hstage : j = l := congrArg (fun a : c.Cells => a.j) h
  subst l
  have hk : RawCellularSubcomplexFrontStages.rawEmbedding d c seed heff completion j hj k =
      RawCellularSubcomplexFrontStages.rawEmbedding d c seed heff completion j hj m :=
    (EffectiveCellularSubcomplexContainment.occurrenceEmbedding d c j hj).injective h
  have hkm :=
    (RawCellularSubcomplexFrontStages.rawEmbedding d c seed heff completion j hj).injective hk
  cases hkm
  rfl

/-- The full raw occurrence embedding preserves the exact original I-generator label. -/
theorem rawLabel (a : (front d c seed heff completion).Cells) :
    a.i = (rawEmbedding d c seed heff completion a).i :=
  RawCellularSubcomplexFrontStages.label d c seed heff completion a.j a.hj a.k

/-- The front cell retains its whole raw codomain map and the actual pushout inclusion. -/
theorem rawCell (a : (front d c seed heff completion).Cells) :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    a.ι = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
      (rawLabel d c seed heff completion a)) ≫
        (rawEmbedding d c seed heff completion a).ι ≫ pushout.inl seed.inclusion completion := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  rcases a with ⟨j, hj, k⟩
  have h := RawCellularSubcomplexFrontStages.cell d c seed heff completion j hj k
  have hcast :
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (RawCellularSubcomplexFrontStages.label d c seed heff completion j hj k)) =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawLabel d c seed heff completion
          ({ j := j, hj := hj, k := k } : (front d c seed heff completion).Cells))) := rfl
  change (RawCellularSubcomplexFrontStages.attachment d c seed heff completion j hj).cell k ≫
      (endpoint d c seed completion).ι.app (Order.succ j) = _
  refine (congrArg (fun i => i ≫ (endpoint d c seed completion).ι.app (Order.succ j)) h).trans ?_
  erw [Category.assoc, Category.assoc, endpoint_inl]
  change _ = _ ≫ ((c.attachCells j hj).cell
    (RawCellularSubcomplexFrontStages.rawEmbedding d c seed heff completion j hj k) ≫
      c.incl.app (Order.succ j)) ≫ pushout.inl seed.inclusion completion
  rw [Category.assoc]
  exact congrArg (fun i => i ≫ _) hcast

theorem outside_stage (a : {a : c.Cells // a ∉ seed.support}) :
    ¬ ∃ k : (seed.complex.attachCells a.1.j a.1.hj).ι,
      seed.cellIndex a.1.j a.1.hj k = a.1.k := by
  rintro ⟨k, hk⟩
  apply a.2
  change ∃ b : seed.complex.Cells, seed.originalCell b = a.1
  refine ⟨{ j := a.1.j, hj := a.1.hj, k := k }, ?_⟩
  exact congrArg
    (fun k : (c.attachCells a.1.j a.1.hj).ι =>
      ({ j := a.1.j, hj := a.1.hj, k := k } : c.Cells)) hk

def toFrontCell (a : {a : c.Cells // a ∉ seed.support}) :
    (front d c seed heff completion).Cells where
  j := a.1.j
  hj := a.1.hj
  k := (RawCellularSubcomplexFrontStages.rawEquiv d c seed heff completion a.1.j a.1.hj).symm
    ⟨a.1.k, outside_stage d c seed a⟩

theorem toFrontCell_image (a : {a : c.Cells // a ∉ seed.support}) :
    rawEmbedding d c seed heff completion (toFrontCell d c seed heff completion a) = a.1 :=
  congrArg
    (fun k : (c.attachCells a.1.j a.1.hj).ι =>
      ({ j := a.1.j, hj := a.1.hj, k := k } : c.Cells))
    (RawCellularSubcomplexFrontStages.rawEquiv_symm d c seed heff completion a.1.j a.1.hj
      ⟨a.1.k, outside_stage d c seed a⟩)

/-- Every whole raw occurrence outside the seed embeds in the completed front history. -/
def rawToFront : {a : c.Cells // a ∉ seed.support} ↪ (front d c seed heff completion).Cells where
  toFun := toFrontCell d c seed heff completion
  inj' a b h := Subtype.ext
    ((toFrontCell_image d c seed heff completion a).symm.trans
      ((congrArg (rawEmbedding d c seed heff completion) h).trans
        (toFrontCell_image d c seed heff completion b)))

/-- The raw-to-front embedding projects to the exact original raw occurrence. -/
theorem rawToFront_image (a : {a : c.Cells // a ∉ seed.support}) :
    rawEmbedding d c seed heff completion (rawToFront d c seed heff completion a) = a.1 :=
  toFrontCell_image d c seed heff completion a

/-- The raw-to-front embedding retains the original generating I-label. -/
theorem rawToFront_label (a : {a : c.Cells // a ∉ seed.support}) :
    (rawToFront d c seed heff completion a).i = a.1.i :=
  (rawLabel d c seed heff completion _).trans
    (congrArg (fun a : c.Cells => a.i) (rawToFront_image d c seed heff completion a))

/-- The whole raw codomain map is retained under the exact front pushout inclusion. -/
theorem rawToFront_cell (a : {a : c.Cells // a ∉ seed.support}) :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    (rawToFront d c seed heff completion a).ι =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawToFront_label d c seed heff completion a)) ≫ a.1.ι ≫
          pushout.inl seed.inclusion completion := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let b := rawToFront d c seed heff completion a
  let r := rawEmbedding d c seed heff completion b
  have h : r = a.1 := rawToFront_image d c seed heff completion a
  have ht : eqToHom (congrArg (fun z : c.Cells => z.i.1.right) h) ≫ a.1.ι = r.ι :=
    EffectiveCellularSubcomplexContainment.ambientCell_transport (d := d) (c := c) r a.1 h
  have hcast :
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right) (rawLabel d c seed heff completion b)) ≫
        eqToHom (congrArg (fun z : c.Cells => z.i.1.right) h) =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawToFront_label d c seed heff completion a)) := by
    rw [eqToHom_trans]
  calc
    _ = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawLabel d c seed heff completion b)) ≫ r.ι ≫ pushout.inl seed.inclusion completion :=
      rawCell d c seed heff completion b
    _ = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawLabel d c seed heff completion b)) ≫
          (eqToHom (congrArg (fun z : c.Cells => z.i.1.right) h) ≫ a.1.ι) ≫
            pushout.inl seed.inclusion completion :=
      congrArg (fun i => eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (rawLabel d c seed heff completion b)) ≫ i ≫ pushout.inl seed.inclusion completion) ht.symm
    _ = _ := by
      rw [Category.assoc, ← Category.assoc, hcast]


/-- A completed occurrence is outside the seed's actual occurrence support. -/
theorem rawEmbedding_not_mem_support (a : (front d c seed heff completion).Cells) :
    rawEmbedding d c seed heff completion a ∉ seed.support := by
  rintro ⟨b, hb⟩
  rcases a with ⟨j, hj, k⟩
  rcases b with ⟨l, hl, m⟩
  have hStage : l = j := congrArg (fun z : c.Cells => z.j) hb
  subst l
  have hIndex : seed.cellIndex j hj m =
      RawCellularSubcomplexFrontStages.rawEmbedding d c seed heff completion j hj k :=
    (EffectiveCellularSubcomplexContainment.occurrenceEmbedding d c j hj).injective hb
  exact (RawCellularSubcomplexFrontStages.rawEquiv d c seed heff completion j hj k).2
    ⟨m, hIndex.trans (RawCellularSubcomplexFrontStages.rawEquiv_val d c seed heff
      completion j hj k).symm⟩

/-- The full front is indexed by exactly the original occurrences outside the seed. -/
def rawComplementEquiv : (front d c seed heff completion).Cells ≃
    {a : c.Cells // a ∉ seed.support} where
  toFun a := ⟨rawEmbedding d c seed heff completion a,
    rawEmbedding_not_mem_support d c seed heff completion a⟩
  invFun a := rawToFront d c seed heff completion a
  left_inv _a := (rawEmbedding d c seed heff completion).injective
    (rawToFront_image d c seed heff completion _)
  right_inv a := Subtype.ext (rawToFront_image d c seed heff completion a)

end HomotopicalAlgebra.RawCellularSubcomplexFrontComplex

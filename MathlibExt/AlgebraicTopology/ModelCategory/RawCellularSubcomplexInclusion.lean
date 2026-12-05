/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.RawCellularSubcomplexFrontComplex

/-!
# The original complementary history of a subcomplex inclusion

Completing the selected endpoint by its identity gives a relative cell complex
on the original order. Transport only its endpoint along the inverse of the
actual ambient pushout injection. The original inclusion is the resulting
whole arrow, and each successor attachment is unchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits SmallObject

namespace HomotopicalAlgebra.RawCellularSubcomplexInclusion

open RawCellularSubcomplexFrontComplex

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (seed : CellularSubcomplex c)

/-- The self-completed endpoint compares to the ambient endpoint by the literal pushout leg. -/
def endpointIso :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    pushout seed.inclusion (𝟙 seed.endpoint) ≅ Y := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  letI : IsIso (𝟙 seed.endpoint) := (Iso.refl seed.endpoint).isIso_hom
  exact (asIso (pushout.inl seed.inclusion (𝟙 seed.endpoint))).symm

/-- The endpoint chart has the original ambient-side pushout injection as its inverse. -/
theorem endpointIso_inv :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    (endpointIso d c seed).inv = pushout.inl seed.inclusion (𝟙 seed.endpoint) := rfl

/-- The completion-side pushout injection followed by the chart is the original inclusion. -/
theorem endpoint_fac :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    pushout.inr seed.inclusion (𝟙 seed.endpoint) ≫ (endpointIso d c seed).hom =
      seed.inclusion := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  have h := pushout.condition (f := seed.inclusion) (g := 𝟙 seed.endpoint)
  have h' : seed.inclusion ≫ (endpointIso d c seed).inv =
      pushout.inr seed.inclusion (𝟙 seed.endpoint) := h.trans (Category.id_comp _)
  exact (congrArg (fun a => a ≫ (endpointIso d c seed).hom) h'.symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun q => seed.inclusion ≫ q) (endpointIso d c seed).inv_hom_id).trans
        (Category.comp_id _)))

/-- The whole-arrow transport leaves the selected endpoint fixed. -/
def arrowIso :
    let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
    let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
    Arrow.mk (pushout.inr seed.inclusion (𝟙 seed.endpoint)) ≅ Arrow.mk seed.inclusion := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  exact Arrow.isoMk (Iso.refl seed.endpoint) (endpointIso d c seed)
    ((Category.id_comp _).trans (endpoint_fac d c seed).symm)

variable (heff : EffectiveCofibrations C)

/-- The original subcomplex inclusion has the actual complementary relative `I`-history. -/
def inclusionFront : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) seed.inclusion := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let H := front d c seed heff (𝟙 seed.endpoint)
  exact
    { toTransfiniteCompositionOfShape := H.toTransfiniteCompositionOfShape.ofArrowIso
        (arrowIso d c seed)
      attachCells := H.attachCells }

/-- The transport uses the same occurrence at each original successor. -/
def occurrenceEquiv : (inclusionFront d c seed heff).Cells ≃
    (front d c seed heff (𝟙 seed.endpoint)).Cells where
  toFun a := ⟨a.j, a.hj, a.k⟩
  invFun a := ⟨a.j, a.hj, a.k⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

/-- Every remaining ambient occurrence is present, with no quotient by a generating label. -/
def complementEquiv : (inclusionFront d c seed heff).Cells ≃
    {a : c.Cells // a ∉ seed.support} :=
  (occurrenceEquiv d c seed heff).trans (rawComplementEquiv d c seed heff (𝟙 seed.endpoint))

/-- The transported cell map into the ambient object is the original ambient cell map. -/
theorem complement_cell (a : (inclusionFront d c seed heff).Cells) :
    let b := (complementEquiv d c seed heff a).1
    a.ι = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
      (rawLabel d c seed heff (𝟙 seed.endpoint) (occurrenceEquiv d c seed heff a))) ≫ b.ι := by
  let _ : d.I.IsCardinalForSmallObjectArgument κ := d.I_smallObject
  let _ : HasPushouts C := SmallObject.hasPushouts d.I κ
  let b := occurrenceEquiv d c seed heff a
  have hb : a.ι = b.ι ≫ (endpointIso d c seed).hom := (Category.assoc _ _ _).symm
  let label := eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
    (rawLabel d c seed heff (𝟙 seed.endpoint) b))
  let raw := (rawEmbedding d c seed heff (𝟙 seed.endpoint) b).ι
  change a.ι = label ≫ raw
  have hLeg : pushout.inl seed.inclusion (𝟙 seed.endpoint) ≫ (endpointIso d c seed).hom = 𝟙 Y :=
    (endpointIso d c seed).inv_hom_id
  refine hb.trans ((congrArg (fun m => m ≫ (endpointIso d c seed).hom)
    (rawCell d c seed heff (𝟙 seed.endpoint) b)).trans ?_)
  erw [Category.assoc, Category.assoc, hLeg, Category.comp_id]

end HomotopicalAlgebra.RawCellularSubcomplexInclusion

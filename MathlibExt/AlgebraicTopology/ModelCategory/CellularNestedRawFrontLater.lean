/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedRawFrontComparison

/-!
# The later complementary history after one common seed completion

The comparison of the two actual completion pushouts is itself the front of
the larger seed after completing it along the original left pushout leg.
Transport its whole endpoint without changing the original order or the
successor attachment records.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace HomotopicalAlgebra.CellularNestedRawFrontLater

open EffectiveCellularSubcomplexContainment
open CellularNestedRawFrontComparison RawCellularSubcomplexFrontComplex

universe u v w

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

/-- The completion map for the larger seed is the original left coprojection. -/
abbrev laterCompletion : t.endpoint ⟶ smallPoint d hCell c s t hst k :=
  pushout.inl (a d hCell c s t hst) k

/-- The endpoint chart is induced by the actual nested comparison pushout. -/
def endpointIso : pushout t.inclusion (laterCompletion d hCell c s t hst k) ≅
    largePoint d c s k :=
  (comparison_isPushout d hCell c s t hst k).flip.isoPushout.symm

/-- The ambient-side leg in the later pushout is the original ambient-side injection. -/
theorem endpoint_inl :
    pushout.inl t.inclusion (laterCompletion d hCell c s t hst k) ≫
      (endpointIso d hCell c s t hst k).hom = pushout.inl s.inclusion k :=
  (comparison_isPushout d hCell c s t hst k).flip.inl_isoPushout_inv

/-- The larger completion-side leg is the actual comparison, not a new map. -/
theorem endpoint_inr :
    pushout.inr t.inclusion (laterCompletion d hCell c s t hst k) ≫
      (endpointIso d hCell c s t hst k).hom = comparison d hCell c s t hst k :=
  (comparison_isPushout d hCell c s t hst k).flip.inr_isoPushout_inv

/-- The comparison leaves the actual larger completion point fixed on the source side. -/
def arrowIso : Arrow.mk (pushout.inr t.inclusion (laterCompletion d hCell c s t hst k)) ≅
    Arrow.mk (comparison d hCell c s t hst k) :=
  Arrow.isoMk (Iso.refl _) (endpointIso d hCell c s t hst k)
    ((Category.id_comp _).trans (endpoint_inr d hCell c s t hst k).symm)

/-- The comparison has the actual complementary history outside the larger seed. -/
def laterFront : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily)
    (comparison d hCell c s t hst k) :=
  let F := front d c t hCell.effectiveCofibrations (laterCompletion d hCell c s t hst k)
  { toTransfiniteCompositionOfShape :=
      F.toTransfiniteCompositionOfShape.ofArrowIso (arrowIso d hCell c s t hst k)
    attachCells := F.attachCells }

/-- Only the endpoint is transported, so every actual successor occurrence is unchanged. -/
def occurrenceEquiv : (laterFront d hCell c s t hst k).Cells ≃
    (front d c t hCell.effectiveCofibrations (laterCompletion d hCell c s t hst k)).Cells where
  toFun a := ⟨a.j, a.hj, a.k⟩
  invFun a := ⟨a.j, a.hj, a.k⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

/-- This relative comparison attaches precisely the ambient occurrences outside the larger seed. -/
def complementEquiv : (laterFront d hCell c s t hst k).Cells ≃
    {a : c.Cells // a ∉ t.support} :=
  (occurrenceEquiv d hCell c s t hst k).trans
    (rawComplementEquiv d c t hCell.effectiveCofibrations (laterCompletion d hCell c s t hst k))

/-- The transported occurrence keeps the original ambient cell followed by the same left leg. -/
theorem complement_cell (cell : (laterFront d hCell c s t hst k).Cells) :
    let original := occurrenceEquiv d hCell c s t hst k cell
    let raw := (complementEquiv d hCell c s t hst k cell).1
    cell.ι = eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
      (rawLabel d c t hCell.effectiveCofibrations (laterCompletion d hCell c s t hst k)
        original)) ≫ raw.ι ≫ pushout.inl s.inclusion k := by
  let δ := laterCompletion d hCell c s t hst k
  let original := occurrenceEquiv d hCell c s t hst k cell
  let e := endpointIso d hCell c s t hst k
  have hTransport : cell.ι = original.ι ≫ e.hom := (Category.assoc _ _ _).symm
  refine hTransport.trans ((congrArg (fun map => map ≫ e.hom)
    (rawCell d c t hCell.effectiveCofibrations δ original)).trans ?_)
  erw [Category.assoc, Category.assoc, endpoint_inl d hCell c s t hst k]
  rfl

/-- The bottom-to-endpoint comparison retains the original fixed completion injection. -/
theorem completion_fac :
    pushout.inr (a d hCell c s t hst) k ≫
      ((laterFront d hCell c s t hst k).isoBot.inv ≫
        (laterFront d hCell c s t hst k).incl.app ⊥) = pushout.inr s.inclusion k :=
  (congrArg (fun q => pushout.inr (a d hCell c s t hst) k ≫ q)
    (laterFront d hCell c s t hst k).fac).trans (comparison_inr d hCell c s t hst k)

end HomotopicalAlgebra.CellularNestedRawFrontLater

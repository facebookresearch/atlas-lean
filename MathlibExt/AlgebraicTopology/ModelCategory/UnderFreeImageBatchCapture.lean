/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageUnionCapture
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# A finite batch of free-source factors at one original stage

Advance supplied base stage factors to a named common stage, then insert each into the union
restricted to the original incidences. This construction does not pass through an endpoint-only
factorization. The budget on that same union is the caller's original budget.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageUnionCapture

section CommonStage

variable {E O : Type w} [Fintype E] [LinearOrder O] [OrderBot O]

/-- A finite batch of actual stages has a common stage in the original order. -/
def batchMax (birth : E → O) : O := Finset.univ.sup birth

/-- Each original stage maps to the same finite supremum. -/
theorem le_batchMax (birth : E → O) (i : E) : birth i ≤ batchMax birth :=
  Finset.le_sup (Finset.mem_univ i)

end CommonStage

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C]
  [HasColimitsOfSize.{w, w} C] {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  {d : CofibrantGenerationData C κ}
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {D : C} {U V : Under D} {f : U ⟶ V}
  {c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f.right}
  {E I : Type w} (t : I → CellularSubcomplex c) (e : E ↪ I) (h : EffectiveCofibrations C)

/-- Advance a particular original factor along the stage map of the same retained piece. -/
@[implicit_reducible]
def advanceFactor {A : C} (i : E) {j cut : O} (hcut : j ≤ cut)
    (b : A ⟶ (t (e i)).complex.F.obj j) : A ⟶ (t (e i)).complex.F.obj cut :=
  b ≫ (t (e i)).complex.F.map (homOfLE hcut)

omit [HasBinaryCoproducts C] [HasColimitsOfSize.{w, w} C] in
/-- Advancing the original factor is compatible with the chosen whole cocone of its piece. -/
theorem advanceFactor_leg {A : C} (i : E) {j cut : O} (hcut : j ≤ cut)
    (b : A ⟶ (t (e i)).complex.F.obj j) :
    advanceFactor t e i hcut b ≫ (t (e i)).complex.incl.app cut =
      b ≫ (t (e i)).complex.incl.app j := by
  let s := t (e i)
  have hw : s.complex.F.map (homOfLE hcut) ≫ s.complex.incl.app cut =
      s.complex.incl.app j := (Cocone.mk s.endpoint s.complex.incl).w (homOfLE hcut)
  exact (Category.assoc _ _ _).trans (congrArg (fun m => b ≫ m) hw)

/-- A common named stage receives the entire supplied batch, with each original source retained. -/
@[implicit_reducible]
def batchFactor {A : E → C} (birth : E → O) (cut : O) (hcut : ∀ i, birth i ≤ cut)
    (b : ∀ i, A i ⟶ (t (e i)).complex.F.obj (birth i)) (i : E) :
    (Under.costar D).obj (A i) ⟶ (selected (restrictedUnion t e h)).complex.F.obj cut :=
  incidentFactor t e h i cut (advanceFactor t e i (hcut i) (b i))

/-- At the common cut, the free summand recovers the advanced factor followed by the piece leg. -/
theorem batchFactor_inr {A : E → C} (birth : E → O) (cut : O) (hcut : ∀ i, birth i ≤ cut)
    (b : ∀ i, A i ⟶ (t (e i)).complex.F.obj (birth i)) (i : E) :
    coprod.inr ≫ (batchFactor t e h birth cut hcut b i).right =
      advanceFactor t e i (hcut i) (b i) ≫ (incidentStage t e h i cut).right := by
  let Z := (selected (t (e i))).complex.F.obj cut
  let m := incidentStage t e h i cut
  let b' : A i ⟶ Z.right := advanceFactor t e i (hcut i) (b i)
  change coprod.inr ≫ (counitFactor (Z := Z) b' ≫ m).right = b' ≫ m.right
  calc
    _ = (coprod.inr ≫ (counitFactor b').right) ≫ m.right := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun k => k ≫ m.right) (counitFactor_inr (Z := Z) b')

/-- The advanced mate factors the actual input at the common named stage of the restricted union. -/
theorem batchFactor_fac {A : E → C} (birth : E → O) (cut : O) (hcut : ∀ i, birth i ≤ cut)
    (b : ∀ i, A i ⟶ (t (e i)).complex.F.obj (birth i))
    (g : ∀ i, (Under.costar D).obj (A i) ⟶ V)
    (hb : ∀ i, (b i ≫ (t (e i)).complex.incl.app (birth i)) ≫ (t (e i)).inclusion = baseMate (g i))
    (i : E) : batchFactor t e h birth cut hcut b i ≫
      stageToTarget (restrictedUnion t e h) cut = g i := by
  let s := t (e i)
  let b' := advanceFactor t e i (hcut i) (b i)
  have hbase : b' ≫ (s.complex.incl.app cut ≫ s.inclusion) = baseMate (g i) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun m => m ≫ s.inclusion) (advanceFactor_leg t e i (hcut i) (b i))).trans (hb i))
  change (stageFactor s cut b' ≫ incidentStage t e h i cut) ≫
    stageToTarget (restrictedUnion t e h) cut = g i
  rw [Category.assoc, incidentStage_toTarget]
  exact stageFactor_fac s cut b' (g i) hbase

/-- Bind the actual free images of the base batch to the actual target by its original counit. -/
@[implicit_reducible]
def freeInputs {A : E → C} (p : ∀ i, A i ⟶ V.right) (i : E) :
    (Under.costar D).obj (A i) ⟶ V := counitFactor (Z := V) (p i)

omit [ModelCategory C] [HasColimitsOfSize.{w, w} C] in
/-- The base mate of each literal free input is exactly that original input. -/
theorem baseMate_freeInputs {A : E → C} (p : ∀ i, A i ⟶ V.right) (i : E) :
    baseMate (freeInputs p i) = p i :=
  (baseMate_inr (freeInputs p i)).trans (counitFactor_inr (Z := V) (p i))

/-- The input batch shares one named original stage and one unchanged union budget. -/
theorem bounded_batch {A : E → C} {Γ : Cardinal.{w}} (γ : I → Cardinal.{w})
    (hγ : ∀ i : E, Cardinal.mk (t (e i)).complex.Cells ≤ γ (e i))
    (hΓ : Cardinal.sum (fun i : E => γ (e i)) ≤ Γ)
    (birth : E → O) (cut : O) (hcut : ∀ i, birth i ≤ cut)
    (p : ∀ i, A i ⟶ V.right) (b : ∀ i, A i ⟶ (t (e i)).complex.F.obj (birth i))
    (hb : ∀ i, (b i ≫ (t (e i)).complex.incl.app (birth i)) ≫ (t (e i)).inclusion = p i) :
    Cardinal.mk (selected (restrictedUnion t e h)).complex.Cells ≤ Γ ∧
      (∀ i, batchFactor t e h birth cut hcut b i ≫ stageToTarget (restrictedUnion t e h) cut =
        freeInputs p i) ∧
      (∀ i, ((Under.costar D).obj (A i)).hom ≫ (batchFactor t e h birth cut hcut b i).right =
        ((selected (restrictedUnion t e h)).complex.F.obj cut).hom) :=
  ⟨(restricted_count t e h γ hγ).trans hΓ,
    batchFactor_fac t e h birth cut hcut b (freeInputs p)
      (fun i => (hb i).trans (baseMate_freeInputs p i).symm),
    fun i => Under.w (batchFactor t e h birth cut hcut b i)⟩

end HomotopicalAlgebra.UnderFreeImageUnionCapture

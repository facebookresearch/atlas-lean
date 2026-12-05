/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageSelectedSubcomplex

/-!
# Captured free-source factors in the chosen history under a fixed root

The original adjunction lifts the supplied base factor without changing the stage or the bound.
A factor at the selected endpoint does not by itself choose a factor at any earlier stage.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.UnderFreeImageCellComplex

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] {D A : C}

/-- The base mate of the supplied original free-source probe. -/
@[implicit_reducible]
def baseMate {Z : Under D} (g : (Under.costar D).obj A ⟶ Z) : A ⟶ Z.right :=
  (Under.costarAdjForget D).homEquiv A Z g

/-- The mate uses the original injection of the free summand. -/
theorem baseMate_inr {Z : Under D} (g : (Under.costar D).obj A ⟶ Z) :
    baseMate g = coprod.inr ≫ g.right :=
  ((Under.costarAdjForget D).homEquiv_unit A Z g).trans <|
    congrArg (fun k => k ≫ g.right) (UnderFreeImageAttachCells.costar_unit D A)

/-- The actual counit lifts a supplied base factor under the given root. -/
@[implicit_reducible]
def counitFactor {Z : Under D} (b : A ⟶ Z.right) : (Under.costar D).obj A ⟶ Z :=
  (Under.costar D).map b ≫ (Under.costarAdjForget D).counit.app Z

/-- The lifted factor sends the free summand to the supplied base factor. -/
theorem counitFactor_inr {Z : Under D} (b : A ⟶ Z.right) :
    coprod.inr ≫ (counitFactor b).right = b :=
  (UnderFreeImageAttachCells.inr_costarMap_comp D b _).trans
    ((congrArg (fun m => b ≫ m) (UnderFreeImageAttachCells.inr_costarCounit D Z)).trans
      (Category.comp_id _))

/-- The lifted factor sends the root summand to the actual original root of the target. -/
theorem counitFactor_inl {Z : Under D} (b : A ⟶ Z.right) :
    coprod.inl ≫ (counitFactor b).right = Z.hom :=
  (congrArg (fun m => m ≫ (counitFactor b).right)
    (UnderFreeImageAttachCells.costar_root D A).symm).trans (Under.w (counitFactor b))

/-- Naturality of the original counit lifts the actual base factorization as an equality. -/
theorem counitFactor_fac {Z W : Under D} (b : A ⟶ Z.right) (l : Z ⟶ W)
    (g : (Under.costar D).obj A ⟶ W) (hb : b ≫ l.right = baseMate g) :
    counitFactor b ≫ l = g := by
  let adj := Under.costarAdjForget D
  calc
    _ = (adj.homEquiv A Z).symm b ≫ l :=
      congrArg (fun m => m ≫ l) (adj.homEquiv_counit (g := b)).symm
    _ = (adj.homEquiv A W).symm (b ≫ l.right) :=
      (adj.homEquiv_naturality_right_symm b l).symm
    _ = _ := (congrArg (adj.homEquiv A W).symm hb).trans ((adj.homEquiv A W).symm_apply_apply g)

variable {P : MorphismProperty C} {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O]
  [WellFoundedLT O] {U V : Under D} {f : U ⟶ V}
  {c : RelativeCellComplex.{w} (fun _ : O => P.homFamily) f.right}
  (s : CellularSubcomplex c)

/-- The named selected stage has the original selected cocone leg into the actual target. -/
@[implicit_reducible]
def stageToTarget (j : O) : (selected s).complex.F.obj j ⟶ V :=
  (selected s).complex.incl.app j ≫ (selected s).inclusion

/-- The same leg goes through the actual ambient stage comparison and the original whole leg. -/
theorem stageToTarget_eq (j : O) : stageToTarget s j =
    (selected s).comparison.app j ≫ (imageHistory c).incl.app j :=
  (selected s).comparison_endpoint j

/-- Use the actual counit of the named selected stage, not a new stage choice. -/
@[implicit_reducible]
def stageFactor (j : O) (b : A ⟶ s.complex.F.obj j) :
    (Under.costar D).obj A ⟶ (selected s).complex.F.obj j :=
  counitFactor (Z := (selected s).complex.F.obj j) b

/-- A supplied factor at the named stage lifts to the original relative factorization. -/
theorem stageFactor_fac (j : O) (b : A ⟶ s.complex.F.obj j)
    (g : (Under.costar D).obj A ⟶ V)
    (hb : b ≫ (s.complex.incl.app j ≫ s.inclusion) = baseMate g) :
    stageFactor s j b ≫ stageToTarget s j = g :=
  counitFactor_fac (Z := (selected s).complex.F.obj j) (W := V) b (stageToTarget s j) g hb

/-- Transport the base endpoint factor at the same supplied selected subcomplex. -/
@[implicit_reducible]
def endpointFactor (b : A ⟶ s.endpoint) : (Under.costar D).obj A ⟶ (selected s).endpoint :=
  counitFactor (Z := (selected s).endpoint) b

/-- The actual base mate factorization gives the original relative endpoint factorization. -/
theorem endpointFactor_fac (b : A ⟶ s.endpoint) (g : (Under.costar D).obj A ⟶ V)
    (hb : b ≫ s.inclusion = baseMate g) : endpointFactor s b ≫ (selected s).inclusion = g :=
  counitFactor_fac (Z := (selected s).endpoint) (W := V) b (selected s).inclusion g hb

/-- The same occurrence type supplies the unchanged compactness bound in the chosen history. -/
theorem selected_cell_count :
    Cardinal.mk (selected s).complex.Cells = Cardinal.mk s.complex.Cells :=
  (Cardinal.mk_congr (imageCellsEquiv (f := selectedHom s) s.complex)).symm

/-- One application of the given base capture gives the same selected witness under the root. -/
theorem capture_on_imageHistory {γ : Cardinal.{w}} (hA : IsCellularCompactAt.{w} P A γ)
    (g : (Under.costar D).obj A ⟶ V) :
    ∃ t : CellularSubcomplex c, Cardinal.mk (selected t).complex.Cells ≤ γ ∧
      ∃ b : A ⟶ t.endpoint, b ≫ t.inclusion = baseMate g ∧
        endpointFactor t b ≫ (selected t).inclusion = g := by
  obtain ⟨t, ht, b, hb⟩ := hA O U.right V.right f.right c (baseMate g)
  exact ⟨t, (selected_cell_count t).le.trans ht, b, hb, endpointFactor_fac t b g hb⟩

end HomotopicalAlgebra.UnderFreeImageCellComplex

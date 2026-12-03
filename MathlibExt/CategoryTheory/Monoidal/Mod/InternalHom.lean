/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado

module

public import MathlibExt.CategoryTheory.Monoidal.Mod.TensorHom
public import MathlibExt.CategoryTheory.Monoidal.ModLimits
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Linear-map equalizers with the target scalar action

The ambient internal Hom into a left module carries the action obtained by
postcomposition with the target action. The scalar crosses the source using
`(β_ X A.X).hom`. The equalizer of the pre- and post-action maps has this
induced target action.

The distinct `internalHomFromSource` construction acts by the source and uses
`(β_ A M.X).inv`. No equality between these two crossings or actions is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj
open scoped CategoryTheory.MonObj

universe v u

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
variable [BraidedCategory C] [MonoidalClosed C]
/-- In a braided closed monoidal category, any monoid `R` acts on `[U, N.X]` by
postcomposition with the action on `N`: `(r • f)(u) = r • f(u)`. The scalar crosses `U`
by `(β_ U R).hom`; neither commutativity of `R` nor an action on `U` is required. -/
noncomputable abbrev internalHomAuxiliaryOfMonObj (R : C) [MonObj R] (U : C)
    (N : Mod C R) : Mod C R := by
  let H := (CategoryTheory.ihom U).obj N.X
  let q : U ⊗ (R ⊗ H) ⟶ N.X :=
    (α_ U R H).inv ≫ ((β_ U R).hom ▷ H) ≫
      (α_ R U H).hom ≫ (R ◁ (CategoryTheory.ihom.ev U).app N.X) ≫ N.mod.smul
  let act : R ⊗ H ⟶ H := MonoidalClosed.curry q
  refine { X := H, mod := { smul := act, one_smul := ?_, mul_smul := ?_ } }
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    dsimp only [act, q, H]
    change (U ◁ (η[R] ▷ H)) ≫ (α_ U R H).inv ≫
        ((β_ U R).hom ▷ H) ≫ (α_ R U H).hom ≫
        (R ◁ (CategoryTheory.ihom.ev U).app N.X) ≫ N.mod.smul =
      (U ◁ (λ_ H).hom) ≫ (CategoryTheory.ihom.ev U).app N.X
    have h : (U ◁ (η[R] ▷ H)) ≫ (α_ U R H).inv ≫
        ((β_ U R).hom ▷ H) ≫ (α_ R U H).hom ≫
        (R ◁ (CategoryTheory.ihom.ev U).app N.X) =
      (U ◁ (λ_ H).hom) ≫ (CategoryTheory.ihom.ev U).app N.X ≫
        (λ_ N.X).inv ≫ (η[R] ▷ N.X) := by
      slice_lhs 1 2 => rw [associator_inv_naturality_middle]
      slice_lhs 2 3 => rw [← comp_whiskerRight,
        braiding_naturality_right, comp_whiskerRight]
      slice_lhs 3 4 => rw [associator_naturality_left]
      slice_lhs 4 5 => rw [← whisker_exchange]
      have hb : (β_ U (𝟙_ C)).hom = (ρ_ U).hom ≫ (λ_ U).inv := by
        rw [← cancel_mono (λ_ U).hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, braiding_leftUnitor]
      rw [hb]
      monoidal
    slice_lhs 1 5 => rw [h]
    simp
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change (U ◁ (μ[R] ▷ H)) ≫ q = MonoidalClosed.uncurry
      ((α_ R R H).hom ≫ (R ◁ act) ≫ act)
    rw [MonoidalClosed.uncurry_natural_left (α_ R R H).hom ((R ◁ act) ≫ act),
      MonoidalClosed.uncurry_natural_left (R ◁ act) act]
    dsimp only [act]
    rw [MonoidalClosed.uncurry_curry]
    let s := (U ◁ (α_ R R H).hom) ≫ (α_ U R (R ⊗ H)).inv ≫
      ((β_ U R).hom ▷ (R ⊗ H)) ≫ (α_ R U (R ⊗ H)).hom
    let w := s ≫ (R ◁ (U ◁ MonoidalClosed.curry q)) ≫
      (R ◁ (CategoryTheory.ihom.ev U).app N.X) ≫ N.mod.smul
    let nrm := (α_ U (R ⊗ R) H).inv ≫ ((β_ U (R ⊗ R)).hom ▷ H) ≫
      (α_ (R ⊗ R) U H).hom ≫ ((R ⊗ R) ◁ (CategoryTheory.ihom.ev U).app N.X) ≫
      (α_ R R N.X).hom ≫ (R ◁ N.mod.smul) ≫ N.mod.smul
    change (U ◁ (μ[R] ▷ H)) ≫ q =
      (U ◁ (α_ R R H).hom) ≫ (U ◁ (R ◁ MonoidalClosed.curry q)) ≫ q
    have hl : (U ◁ (μ[R] ▷ H)) ≫ q = nrm := by
      dsimp only [q, nrm]
      slice_rhs 5 7 => rw [← ModObj.mul_smul_self]
      slice_lhs 1 2 => rw [associator_inv_naturality_middle]
      slice_lhs 2 3 => rw [← comp_whiskerRight,
        braiding_naturality_right, comp_whiskerRight]
      slice_lhs 3 4 => rw [associator_naturality_left]
      slice_lhs 4 5 => rw [← whisker_exchange]
      monoidal
    have hr : (U ◁ (α_ R R H).hom) ≫
        (U ◁ (R ◁ MonoidalClosed.curry q)) ≫ q = w := by
      change (U ◁ (α_ R R H).hom) ≫ (U ◁ (R ◁ MonoidalClosed.curry q)) ≫
          (α_ U R H).inv ≫ ((β_ U R).hom ▷ H) ≫ (α_ R U H).hom ≫
          (R ◁ (CategoryTheory.ihom.ev U).app N.X) ≫ N.mod.smul =
        ((U ◁ (α_ R R H).hom) ≫ (α_ U R (R ⊗ H)).inv ≫
          ((β_ U R).hom ▷ (R ⊗ H)) ≫ (α_ R U (R ⊗ H)).hom) ≫
          (R ◁ (U ◁ MonoidalClosed.curry q)) ≫
          (R ◁ (CategoryTheory.ihom.ev U).app N.X) ≫ N.mod.smul
      dsimp only [H]
      slice_lhs 2 3 => rw [associator_inv_naturality_right]
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 4 5 => rw [associator_naturality_right]
      monoidal
    have hw : w = nrm := by
      dsimp only [w, s]
      slice_lhs 5 6 => rw [← whiskerLeft_comp, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
      dsimp only [q, nrm]
      rw [braiding_tensor_right_hom]
      monoidal
    exact hl.trans (hr.trans hw).symm

/-- The underlying object of the auxiliary target-action module is `[U, N.X]`. -/
theorem internalHomAuxiliaryOfMonObj_obj (R : C) [MonObj R] (U : C) (N : Mod C R) :
    (internalHomAuxiliaryOfMonObj R U N).X = (CategoryTheory.ihom U).obj N.X := rfl

/-- For any monoid `R`, postcomposition with an `R`-module map `g : N ⟶ N'`
defines an `R`-module map `[X, N.X] ⟶ [X, N'.X]` for the target actions. -/
noncomputable abbrev internalHomAuxiliaryOfMonObjMap (R : C) [MonObj R]
    {N N' : Mod C R} (g : N ⟶ N') (X : C) :
    internalHomAuxiliaryOfMonObj R X N ⟶ internalHomAuxiliaryOfMonObj R X N' :=
  Mod.Hom.mk' ((CategoryTheory.ihom X).map g.hom) (by
    let H := (CategoryTheory.ihom X).obj N.X
    let H' := (CategoryTheory.ihom X).obj N'.X
    let u : X ⊗ (R ⊗ H) ⟶ N.X := (α_ X R H).inv ≫
      ((β_ X R).hom ▷ H) ≫ (α_ R X H).hom ≫
      (R ◁ (CategoryTheory.ihom.ev X).app N.X) ≫ N.mod.smul
    let u' : X ⊗ (R ⊗ H') ⟶ N'.X := (α_ X R H').inv ≫
      ((β_ X R).hom ▷ H') ≫ (α_ R X H').hom ≫
      (R ◁ (CategoryTheory.ihom.ev X).app N'.X) ≫ N'.mod.smul
    change MonoidalClosed.curry u ≫ (CategoryTheory.ihom X).map g.hom =
      (R ◁ (CategoryTheory.ihom X).map g.hom) ≫ MonoidalClosed.curry u'
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    change u ≫ g.hom = (X ◁ (R ◁ (CategoryTheory.ihom X).map g.hom)) ≫ u'
    have h₁ := associator_inv_naturality_right X R ((CategoryTheory.ihom X).map g.hom)
    have h₂ := whisker_exchange (β_ X R).hom ((CategoryTheory.ihom X).map g.hom)
    have h₃ := associator_naturality_right R X ((CategoryTheory.ihom X).map g.hom)
    slice_rhs 1 2 => rw [h₁]
    slice_rhs 2 3 => rw [h₂]
    slice_rhs 3 4 => rw [h₃]
    slice_rhs 4 5 => rw [← whiskerLeft_comp,
      CategoryTheory.ihom.ev_naturality, whiskerLeft_comp]
    have hg : (R ◁ g.hom) ≫ N'.mod.smul = N.mod.smul ≫ g.hom :=
      (IsModHom.smul_hom (A := R) (f := g.hom)).symm
    simp only [Category.assoc]
    rw [hg]
    dsimp only [u, u', H, H']
    monoidal)

variable (A : CommMon C)

/-- The ambient internal Hom `[X, N.X]`, with the target action of the commutative monoid `A`. -/
noncomputable abbrev internalHomAuxiliary (X : C) (N : Mod C A.X) : Mod C A.X :=
  internalHomAuxiliaryOfMonObj A.X X N

/-- The underlying object of the commutative auxiliary module is `[X, N.X]`. -/
theorem internalHomAuxiliary_obj (X : C) (N : Mod C A.X) :
    (internalHomAuxiliary A X N).X = (CategoryTheory.ihom X).obj N.X := rfl

/-- The action on `[X, N.X]` is the transpose of forward crossing by `(β_ X A.X).hom`,
evaluation, and the action on `N`. -/
theorem internalHomAuxiliary_smul (X : C) (N : Mod C A.X) :
    (internalHomAuxiliary A X N).mod.smul = MonoidalClosed.curry
      ((α_ X A.X ((CategoryTheory.ihom X).obj N.X)).inv ≫
        ((β_ X A.X).hom ▷ (CategoryTheory.ihom X).obj N.X) ≫
        (α_ A.X X ((CategoryTheory.ihom X).obj N.X)).hom ≫
        (A.X ◁ (CategoryTheory.ihom.ev X).app N.X) ≫ N.mod.smul) := rfl

/-- Precomposition by an ambient map `f : Y ⟶ X` intertwines the auxiliary target actions
on `[X, N.X]` and `[Y, N.X]`. The ambient objects `X` and `Y` need no module actions. -/
theorem internalHomAuxiliary_pre_linear (X Y : C) (f : Y ⟶ X) (N : Mod C A.X) :
    (internalHomAuxiliary A X N).mod.smul ≫ (MonoidalClosed.pre f).app N.X =
      (A.X ◁ (MonoidalClosed.pre f).app N.X) ≫
        (internalHomAuxiliary A Y N).mod.smul := by
  let HX := (CategoryTheory.ihom X).obj N.X
  let HY := (CategoryTheory.ihom Y).obj N.X
  let uX : X ⊗ (A.X ⊗ HX) ⟶ N.X := (α_ X A.X HX).inv ≫
    ((β_ X A.X).hom ▷ HX) ≫ (α_ A.X X HX).hom ≫
    (A.X ◁ (CategoryTheory.ihom.ev X).app N.X) ≫ N.mod.smul
  let uY : Y ⊗ (A.X ⊗ HY) ⟶ N.X := (α_ Y A.X HY).inv ≫
    ((β_ Y A.X).hom ▷ HY) ≫ (α_ A.X Y HY).hom ≫
    (A.X ◁ (CategoryTheory.ihom.ev Y).app N.X) ≫ N.mod.smul
  change MonoidalClosed.curry uX ≫ (MonoidalClosed.pre f).app N.X =
    (A.X ◁ (MonoidalClosed.pre f).app N.X) ≫
      MonoidalClosed.curry uY
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  change (f ▷ (A.X ⊗ HX)) ≫ uX =
    (Y ◁ (A.X ◁ (MonoidalClosed.pre f).app N.X)) ≫ uY
  slice_rhs 1 2 => rw [associator_inv_naturality_right]
  slice_rhs 2 3 => rw [whisker_exchange]
  slice_rhs 3 4 => rw [associator_naturality_right]
  slice_rhs 4 5 => rw [← whiskerLeft_comp,
    MonoidalClosed.id_tensor_pre_app_comp_ev, whiskerLeft_comp]
  slice_lhs 1 2 => rw [associator_inv_naturality_left]
  slice_lhs 2 3 => rw [← comp_whiskerRight,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight]
  slice_lhs 3 4 => rw [associator_naturality_middle]
  dsimp only [uX, uY, HX, HY]
  monoidal

/-- Over a commutative monoid in a braided closed monoidal category, precomposition
by the action on `M` is a module map between the two ambient internal Homs with target action. -/
noncomputable def internalHomPreLinear (M N : Mod C A.X) :
    internalHomAuxiliary A M.X N ⟶ internalHomAuxiliary A (A.X ⊗ M.X) N :=
  Mod.Hom.mk' (Mod.ihomPrecomp M N)
    (internalHomAuxiliary_pre_linear A M.X (A.X ⊗ M.X) M.mod.smul N)

/-- Over a commutative monoid in a braided closed monoidal category, postcomposition
by the action on `N` is a module map between the two ambient internal Homs with target action. -/
noncomputable def internalHomPostLinear (M N : Mod C A.X) :
    internalHomAuxiliary A M.X N ⟶ internalHomAuxiliary A (A.X ⊗ M.X) N :=
  Mod.Hom.mk' (Mod.ihomPostcomp M N) (by
    let H := (CategoryTheory.ihom M.X).obj N.X
    let K := (CategoryTheory.ihom (A.X ⊗ M.X)).obj N.X
    let uM : M.X ⊗ (A.X ⊗ H) ⟶ N.X := (α_ M.X A.X H).inv ≫
      ((β_ M.X A.X).hom ▷ H) ≫ (α_ A.X M.X H).hom ≫
      (A.X ◁ (CategoryTheory.ihom.ev M.X).app N.X) ≫ N.mod.smul
    let p : (A.X ⊗ M.X) ⊗ H ⟶ N.X := (α_ A.X M.X H).hom ≫
      (A.X ◁ (CategoryTheory.ihom.ev M.X).app N.X) ≫ N.mod.smul
    let uAM : (A.X ⊗ M.X) ⊗ (A.X ⊗ K) ⟶ N.X :=
      (α_ (A.X ⊗ M.X) A.X K).inv ≫
      ((β_ (A.X ⊗ M.X) A.X).hom ▷ K) ≫
      (α_ A.X (A.X ⊗ M.X) K).hom ≫
      (A.X ◁ (CategoryTheory.ihom.ev (A.X ⊗ M.X)).app N.X) ≫ N.mod.smul
    change MonoidalClosed.curry uM ≫ Mod.ihomPostcomp M N =
      (A.X ◁ Mod.ihomPostcomp M N) ≫ MonoidalClosed.curry uAM
    apply MonoidalClosed.uncurry_injective
    dsimp only [Mod.ihomPostcomp]
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    change ((A.X ⊗ M.X) ◁ MonoidalClosed.curry uM) ≫ p =
      ((A.X ⊗ M.X) ◁ (A.X ◁ MonoidalClosed.curry p)) ≫ uAM
    let t := (α_ A.X M.X (A.X ⊗ H)).hom ≫
      (A.X ◁ (α_ M.X A.X H).inv) ≫
      (A.X ◁ ((β_ M.X A.X).hom ▷ H)) ≫
      (A.X ◁ (α_ A.X M.X H).hom) ≫
      (α_ A.X A.X (M.X ⊗ H)).inv
    let v := t ≫ ((A.X ⊗ A.X) ◁ (CategoryTheory.ihom.ev M.X).app N.X) ≫
      (α_ A.X A.X N.X).hom ≫ (A.X ◁ N.mod.smul) ≫ N.mod.smul
    let vs := t ≫ ((β_ A.X A.X).hom ▷ (M.X ⊗ H)) ≫
      ((A.X ⊗ A.X) ◁ (CategoryTheory.ihom.ev M.X).app N.X) ≫
      (α_ A.X A.X N.X).hom ≫ (A.X ◁ N.mod.smul) ≫ N.mod.smul
    slice_lhs 1 2 => rw [associator_naturality_right]
    slice_lhs 2 3 => rw [← whiskerLeft_comp,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    have h₁ := associator_inv_naturality_right (A.X ⊗ M.X) A.X
      (MonoidalClosed.curry p)
    have h₂ := whisker_exchange (β_ (A.X ⊗ M.X) A.X).hom
      (MonoidalClosed.curry p)
    have h₃ := associator_naturality_right A.X (A.X ⊗ M.X)
      (MonoidalClosed.curry p)
    slice_rhs 1 2 => rw [h₁]
    slice_rhs 2 3 => rw [h₂]
    slice_rhs 3 4 => rw [h₃]
    slice_rhs 4 5 => rw [← whiskerLeft_comp,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    change (α_ A.X M.X (A.X ⊗ H)).hom ≫ (A.X ◁ uM) ≫ N.mod.smul =
      (α_ (A.X ⊗ M.X) A.X H).inv ≫
      ((β_ (A.X ⊗ M.X) A.X).hom ▷ H) ≫
      (α_ A.X (A.X ⊗ M.X) H).hom ≫ (A.X ◁ p) ≫ N.mod.smul
    have hl : (α_ A.X M.X (A.X ⊗ H)).hom ≫
        (A.X ◁ uM) ≫ N.mod.smul = v := by
      dsimp only [uM, v, t]
      monoidal
    have hr : (α_ (A.X ⊗ M.X) A.X H).inv ≫
        ((β_ (A.X ⊗ M.X) A.X).hom ▷ H) ≫
        (α_ A.X (A.X ⊗ M.X) H).hom ≫ (A.X ◁ p) ≫ N.mod.smul = vs := by
      dsimp only [p, vs, t]
      rw [BraidedCategory.braiding_tensor_left_hom]
      monoidal
    have hcomm : (β_ A.X A.X).hom ▷ N.X ≫
        (α_ A.X A.X N.X).hom ≫ (A.X ◁ N.mod.smul) ≫ N.mod.smul =
        (α_ A.X A.X N.X).hom ≫ (A.X ◁ N.mod.smul) ≫ N.mod.smul := by
      rw [← ModObj.mul_smul_self]
      slice_lhs 1 2 => rw [← comp_whiskerRight, IsCommMonObj.mul_comm]
    have hsv : vs = v := by
      dsimp only [vs, v]
      have hexchange : (β_ A.X A.X).hom ▷ (M.X ⊗ H) ≫
          ((A.X ⊗ A.X) ◁ (CategoryTheory.ihom.ev M.X).app N.X) =
        ((A.X ⊗ A.X) ◁ (CategoryTheory.ihom.ev M.X).app N.X) ≫
          ((β_ A.X A.X).hom ▷ N.X) :=
        (whisker_exchange (β_ A.X A.X).hom
          ((CategoryTheory.ihom.ev M.X).app N.X)).symm
      rw [← Category.assoc ((β_ A.X A.X).hom ▷ (M.X ⊗ H))
        ((A.X ⊗ A.X) ◁ (CategoryTheory.ihom.ev M.X).app N.X)]
      rw [hexchange]
      simp only [Category.assoc]
      rw [hcomm]
    exact hl.trans (hr.trans hsv).symm)

section TargetAction

variable [HasEqualizers C]

/-- In a braided closed monoidal category with equalizers, the target scalar action on
`Hom_A(M, N)` factors `A.X ◁ ihomι M N` followed by the ambient target action through
its canonical linear-map inclusion. Here `A` is a commutative monoid object. -/
noncomputable def internalHomToTargetSMul (M N : Mod C A.X) :
    A.X ⊗ (Mod.ihom M).obj N ⟶ (Mod.ihom M).obj N := by
  let k : A.X ⊗ (Mod.ihom M).obj N ⟶ (CategoryTheory.ihom M.X).obj N.X :=
    (A.X ◁ Mod.ihomι M N) ≫ (internalHomAuxiliary A M.X N).mod.smul
  refine Mod.ihomLift (M := M) (N := N) k
    ((Mod.comp_ihomPrecomp_eq_iff (M := M) (N := N) k).mp ?_)
  have hpre := (internalHomPreLinear A M N).isModHom.smul_hom
  have hpost := (internalHomPostLinear A M N).isModHom.smul_hom
  change (internalHomAuxiliary A M.X N).mod.smul ≫ Mod.ihomPrecomp M N =
    (A.X ◁ Mod.ihomPrecomp M N) ≫
      (internalHomAuxiliary A (A.X ⊗ M.X) N).mod.smul at hpre
  change (internalHomAuxiliary A M.X N).mod.smul ≫ Mod.ihomPostcomp M N =
    (A.X ◁ Mod.ihomPostcomp M N) ≫
      (internalHomAuxiliary A (A.X ⊗ M.X) N).mod.smul at hpost
  dsimp only [k]
  rw [Category.assoc, hpre, ← whiskerLeft_comp_assoc, Mod.ihom_ι_condition,
    whiskerLeft_comp_assoc, ← hpost, ← Category.assoc]

@[reassoc]
private theorem internalHomTargetAction_comp_ihomι (M N : Mod C A.X) :
    internalHomToTargetSMul A M N ≫ Mod.ihomι M N =
      (A.X ◁ Mod.ihomι M N) ≫ (internalHomAuxiliary A M.X N).mod.smul := by
  dsimp only [internalHomToTargetSMul]
  exact Mod.ihomLift_ihomι _ _

/-- In a braided closed monoidal category with equalizers, the object `Hom_A(M, N)` of
`A`-linear maps over a commutative monoid `A` carries the target action
`(a • f)(m) = a • f(m)`. Its carrier is the existing `Mod.ihom`, and the action factors
through its inclusion into the ambient internal Hom. -/
@[instance_reducible]
noncomputable def internalHomToTargetModObj (M N : Mod C A.X) :
    ModObj A.X ((Mod.ihom M).obj N) where
  smul := internalHomToTargetSMul A M N
  one_smul := by
    let V := (CategoryTheory.ihom M.X).obj N.X
    letI instAmbientTargetMod : ModObj A.X V := (internalHomAuxiliary A M.X N).mod
    have hu : (η[A.X] ▷ V) ≫ (internalHomAuxiliary A M.X N).mod.smul =
        (λ_ V).hom := ModObj.one_smul_self A.X V
    apply Mod.ihom_hom_ext
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionUnitIso, Category.assoc]
    rw [internalHomTargetAction_comp_ihomι, ← whisker_exchange_assoc, hu,
      leftUnitor_naturality]
  mul_smul := by
    apply Mod.ihom_hom_ext
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionHomRight, selfLeftAction_actionAssocIso, Category.assoc]
    let H := (Mod.ihom M).obj N
    let V := (CategoryTheory.ihom M.X).obj N.X
    change (μ[A.X] ▷ H) ≫ internalHomToTargetSMul A M N ≫ Mod.ihomι M N =
      (α_ A.X A.X H).hom ≫ (A.X ◁ internalHomToTargetSMul A M N) ≫
        internalHomToTargetSMul A M N ≫ Mod.ihomι M N
    calc
      _ = ((A.X ⊗ A.X) ◁ Mod.ihomι M N) ≫ (μ[A.X] ▷ V) ≫
          (internalHomAuxiliary A M.X N).mod.smul := by
        rw [internalHomTargetAction_comp_ihomι, ← whisker_exchange_assoc]
      _ = (α_ A.X A.X H).hom ≫ (A.X ◁ (A.X ◁ Mod.ihomι M N)) ≫
          (A.X ◁ (internalHomAuxiliary A M.X N).mod.smul) ≫
          (internalHomAuxiliary A M.X N).mod.smul := by
        letI instAmbientTargetMod : ModObj A.X V := (internalHomAuxiliary A M.X N).mod
        have hm : (μ[A.X] ▷ V) ≫ (internalHomAuxiliary A M.X N).mod.smul =
            (α_ A.X A.X V).hom ≫ (A.X ◁ (internalHomAuxiliary A M.X N).mod.smul) ≫
              (internalHomAuxiliary A M.X N).mod.smul := ModObj.mul_smul_self A.X V
        rw [hm, associator_naturality_right_assoc]
      _ = _ := by
        have hr : (A.X ◁ internalHomToTargetSMul A M N) ≫
            internalHomToTargetSMul A M N ≫ Mod.ihomι M N =
          (A.X ◁ (A.X ◁ Mod.ihomι M N)) ≫
            (A.X ◁ (internalHomAuxiliary A M.X N).mod.smul) ≫
            (internalHomAuxiliary A M.X N).mod.smul := by
          calc
            _ = (A.X ◁ internalHomToTargetSMul A M N) ≫
                (A.X ◁ Mod.ihomι M N) ≫ (internalHomAuxiliary A M.X N).mod.smul := by
              rw [internalHomTargetAction_comp_ihomι]
            _ = (A.X ◁ (internalHomToTargetSMul A M N ≫ Mod.ihomι M N)) ≫
                (internalHomAuxiliary A M.X N).mod.smul := by
              rw [whiskerLeft_comp_assoc]
            _ = (A.X ◁ ((A.X ◁ Mod.ihomι M N) ≫
                (internalHomAuxiliary A M.X N).mod.smul)) ≫
                (internalHomAuxiliary A M.X N).mod.smul := by
              rw [internalHomTargetAction_comp_ihomι]
            _ = _ := by rw [whiskerLeft_comp_assoc]
        exact congrArg (fun m : A.X ⊗ (A.X ⊗ H) ⟶ V => (α_ A.X A.X H).hom ≫ m) hr.symm

/-- For a commutative monoid `A` in a braided closed monoidal category with equalizers,
`Hom_A(M, -)` is a functor to left `A`-modules with the target scalar action.
It uses the existing `Mod.ihom` objects and postcomposition maps. -/
noncomputable abbrev internalHomToTarget (M : Mod C A.X) : Mod C A.X ⥤ Mod C A.X where
  obj N := letI := internalHomToTargetModObj A M N; ⟨(Mod.ihom M).obj N⟩
  map {N N'} g := by
    letI := internalHomToTargetModObj A M N
    letI := internalHomToTargetModObj A M N'
    exact Mod.Hom.mk' ((Mod.ihom M).map g) (by
      apply Mod.ihom_hom_ext
      simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight,
        ModObj.smul, internalHomToTargetModObj, Category.assoc]
      have hg := (internalHomAuxiliaryOfMonObjMap A.X g M.X).isModHom.smul_hom
      change (internalHomAuxiliary A M.X N).mod.smul ≫ (CategoryTheory.ihom M.X).map g.hom =
        (A.X ◁ (CategoryTheory.ihom M.X).map g.hom) ≫
          (internalHomAuxiliary A M.X N').mod.smul at hg
      rw [Mod.ihom_map_comp_ihomι, internalHomTargetAction_comp_ihomι_assoc, hg,
        ← whiskerLeft_comp_assoc, ← Mod.ihom_map_comp_ihomι, whiskerLeft_comp_assoc,
        internalHomTargetAction_comp_ihomι])
  map_id N := by ext; simp
  map_comp f g := by ext; simp

/-- The target action on `Hom_A(M, N)` is induced by postcomposition with the action on `N`;
the inclusion into `[M, N]` intertwines these two actions. -/
@[reassoc]
theorem internalHomToTarget_smul_comp_ihomι (M N : Mod C A.X) :
    ((internalHomToTarget A M).obj N).mod.smul ≫ Mod.ihomι M N =
      (A.X ◁ Mod.ihomι M N) ≫ (internalHomAuxiliary A M.X N).mod.smul :=
  internalHomTargetAction_comp_ihomι A M N

end TargetAction

end CategoryTheory.Mod

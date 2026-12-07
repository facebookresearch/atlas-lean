/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ConstantSliceModuleBaseChange
public import MathlibExt.CategoryTheory.Adjunction.CanonicalPullbackSquareCoherence
public import MathlibExt.CategoryTheory.Comma.Over.OverPostFiniteProducts

/-! # Successive reindexing of constant internal modules -/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [HasPullbacks C]

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

local instance (X : C) : (Over.star X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

local notation "★" X => Over.star X
local notation "P[" f "]" => Over.pullback f
local notation "forgetRing[" C "]" => CommRingObjCat.forget₂RingObjCat C
local notation "B[" X "," R "]" => Functor.obj (Functor.mapCommRingObj (Over.star X)) R
local notation "K[" X "," R "," M "]" =>
  Functor.obj (Functor.mapModuleObj (Over.star X)
    (Functor.obj (CommRingObjCat.forget₂RingObjCat _) R)) M

omit [BraidedCategory C] in
private theorem star_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : C) :
    (starPullbackIsoStar (f ≫ g)).hom.app A =
      (pullbackComp f g).hom.app ((★Z).obj A) ≫
        (P[f]).map ((starPullbackIsoStar g).hom.app A) ≫
          (starPullbackIsoStar f).hom.app A := by
  let direct := (starPullbackIsoStar (f ≫ g)).hom.app A
  let comp := (pullbackComp f g).hom.app ((★Z).obj A)
  let mid := (starPullbackIsoStar g).hom.app A
  let last := (starPullbackIsoStar f).hom.app A
  let path := comp ≫ (P[f]).map mid ≫ last
  let xFiber : ((★X).obj A).left ⟶ A := Limits.prod.snd
  let yFiber : ((★Y).obj A).left ⟶ A := Limits.prod.snd
  let zFiber : ((★Z).obj A).left ⟶ A := Limits.prod.snd
  change direct = path
  apply Over.OverMorphism.ext
  apply Limits.prod.hom_ext
  · let base : ((★X).obj A).left ⟶ X := Limits.prod.fst
    have hbase : ((★X).obj A).hom = base := Over.star_obj_hom X A
    exact (congrArg (direct.left ≫ ·) hbase).symm.trans <|
      ((Over.w direct).trans (Over.w path).symm).trans (congrArg (path.left ≫ ·) hbase)
  · have out : last.left ≫ xFiber = pullback.fst ((★Y).obj A).hom f ≫ yFiber :=
      starPullbackIsoStar_hom_app_left_snd f A
    have middle : mid.left ≫ yFiber = pullback.fst ((★Z).obj A).hom g ≫ zFiber :=
      starPullbackIsoStar_hom_app_left_snd g A
    have mapped : ((P[f]).map mid).left ≫ pullback.fst ((★Y).obj A).hom f =
        pullback.fst ((P[g]).obj ((★Z).obj A)).hom f ≫ mid.left :=
      DependentBeckChevalley.overPullbackMap_fst mid
    have flat : comp.left ≫ pullback.fst ((P[g]).obj ((★Z).obj A)).hom f ≫
        pullback.fst ((★Z).obj A).hom g = pullback.fst ((★Z).obj A).hom (f ≫ g) :=
      pullbackComp_hom_app_fst_fst f g ((★Z).obj A)
    have directProj : direct.left ≫ xFiber = pullback.fst ((★Z).obj A).hom (f ≫ g) ≫ zFiber :=
      starPullbackIsoStar_hom_app_left_snd (f ≫ g) A
    change direct.left ≫ xFiber = path.left ≫ xFiber
    dsimp only [path]
    simp only [Over.comp_left, Category.assoc]
    rw [directProj, out, reassoc_of% mapped, middle, reassoc_of% flat]

private def unrestrictHom {D : Type*} [Category* D] [CartesianMonoidalCategory D]
    [BraidedCategory D] {R S : CommRingObjCat D} (e : R ≅ S) {M N : ModuleObjCat S.X}
    (h : (ModuleObjCat.restrictScalars e.hom.hom).obj M ⟶
      (ModuleObjCat.restrictScalars e.hom.hom).obj N) : M ⟶ N := by
  refine ModuleObjCat.Hom.ofPointLaws h.hom (fun {A} x y ↦ (h.linearMap A).map_add x y) ?_
  intro A a x
  let out : A ⟶ N.X := x ≫ h.hom
  have map_smul := IsModHom.map_smul (M := R.X) h.hom (a ≫ e.inv.hom) x
  have p : (a ≫ e.inv.hom) ≫ e.hom.hom = a := by
    have base : e.inv.hom ≫ e.hom.hom = 𝟙 S.X := congrArg CommRingObjCat.Hom.hom e.inv_hom_id
    rw [Category.assoc, base, Category.comp_id]
  have smulM := Mod.scalarRestriction_point_smul e.hom.hom (a ≫ e.inv.hom) x
  have smulN := Mod.scalarRestriction_point_smul e.hom.hom (a ≫ e.inv.hom) out
  rw [p] at smulM smulN
  exact (congrArg (· ≫ h.hom) smulM.symm).trans (map_smul.trans smulN)

private def reindexHom {X Y : C} (f : X ⟶ Y) (R : CommRingObjCat C)
    (M N : ModuleObjCat R.X) (h : K[Y,R,M] ⟶ K[Y,R,N]) : K[X,R,M] ⟶ K[X,R,N] :=
  let rY := (forgetRing[Over Y]).obj B[Y,R]
  let scalar := (constantModulePullbackIso f R M).1
  let m := (constantModulePullbackIso f R M).2
  let n := (constantModulePullbackIso f R N).2
  unrestrictHom scalar (m.inv ≫ ((P[f]).mapModuleObj rY).map h ≫ n.hom)

private theorem reindexHom_carrier {X Y : C} (f : X ⟶ Y) (R : CommRingObjCat C)
    (M N : ModuleObjCat R.X) (h : K[Y,R,M] ⟶ K[Y,R,N]) :
    (reindexHom f R M N h).hom =
      (constantModulePullbackIso f R M).2.inv.hom ≫
        (P[f]).map h.hom ≫ (constantModulePullbackIso f R N).2.hom.hom := rfl

/-- Reindexing an internal linear map between constant modules in one step agrees with successive
reindexing. The scalar comparison from direct to iterated pullback is the native commutative
ring isomorphism whose carrier is `Over.pullbackComp`, and its composite with the two scalar
isomorphisms is the original direct scalar isomorphism. The three module maps are the conjugates
of the original native pullback maps by the corresponding semilinear isomorphisms. -/
theorem constantModuleReindex_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (R : CommRingObjCat C) (M N : ModuleObjCat R.X)
    (h : K[Z,R,M] ⟶ K[Z,R,N]) :
    let direct := (constantModulePullbackIso (f ≫ g) R M).1
    let step := (P[f]).mapCommRingObj.mapIso (constantModulePullbackIso g R M).1 ≪≫
      (constantModulePullbackIso f R M).1
    (∃ e : (P[f ≫ g]).mapCommRingObj.obj B[Z,R] ≅
        (P[f]).mapCommRingObj.obj ((P[g]).mapCommRingObj.obj B[Z,R]),
      e.hom.hom = (pullbackComp f g).hom.app ((★Z).obj R.X) ∧ e ≪≫ step = direct) ∧
    ∃ (hg : K[Y,R,M] ⟶ K[Y,R,N]) (hf hfg : K[X,R,M] ⟶ K[X,R,N]),
      hg.hom = (constantModulePullbackIso g R M).2.inv.hom ≫
        (P[g]).map h.hom ≫ (constantModulePullbackIso g R N).2.hom.hom ∧
      hf.hom = (constantModulePullbackIso f R M).2.inv.hom ≫
        (P[f]).map hg.hom ≫ (constantModulePullbackIso f R N).2.hom.hom ∧
      hfg.hom = (constantModulePullbackIso (f ≫ g) R M).2.inv.hom ≫
        (P[f ≫ g]).map h.hom ≫ (constantModulePullbackIso (f ≫ g) R N).2.hom.hom ∧
      hfg = hf := by
  dsimp only
  constructor
  · let direct := (constantModulePullbackIso (f ≫ g) R M).1
    let step := (P[f]).mapCommRingObj.mapIso (constantModulePullbackIso g R M).1 ≪≫
      (constantModulePullbackIso f R M).1
    refine ⟨direct ≪≫ step.symm, ?_, by simp [direct, step]⟩
    change direct.hom.hom ≫ step.inv.hom = _
    have key : step.hom.hom ≫ step.inv.hom = 𝟙 _ :=
      congrArg CommRingObjCat.Hom.hom step.hom_inv_id
    have comp : direct.hom.hom =
        (pullbackComp f g).hom.app ((★Z).obj R.X) ≫ step.hom.hom := star_comp f g R.X
    rw [comp, Category.assoc, key]
    exact Category.comp_id ((pullbackComp f g).hom.app ((★Z).obj R.X))
  · let hg := reindexHom g R M N h
    let hf := reindexHom f R M N hg
    let hfg := reindexHom (f ≫ g) R M N h
    refine ⟨hg, hf, hfg, reindexHom_carrier g R M N h,
      reindexHom_carrier f R M N hg, reindexHom_carrier (f ≫ g) R M N h, ?_⟩
    apply ModuleObjCat.hom_ext
    change (reindexHom (f ≫ g) R M N h).hom = (reindexHom f R M N (reindexHom g R M N h)).hom
    rw [reindexHom_carrier, reindexHom_carrier, reindexHom_carrier]
    let input : (★Z).obj M.X ⟶ (★Z).obj N.X := h.hom
    change (starPullbackIsoStar (f ≫ g)).inv.app M.X ≫ (P[f ≫ g]).map input ≫
        (starPullbackIsoStar (f ≫ g)).hom.app N.X =
      (starPullbackIsoStar f).inv.app M.X ≫
        (P[f]).map ((starPullbackIsoStar g).inv.app M.X ≫ (P[g]).map input ≫
          (starPullbackIsoStar g).hom.app N.X) ≫ (starPullbackIsoStar f).hom.app N.X
    have iso_eq (A : C) : (starPullbackIsoStar (f ≫ g)).app A =
        (pullbackComp f g).app ((★Z).obj A) ≪≫
          (P[f]).mapIso ((starPullbackIsoStar g).app A) ≪≫ (starPullbackIsoStar f).app A :=
      Iso.ext (star_comp f g A)
    have inv_eq := congrArg Iso.inv (iso_eq M.X)
    have hom_eq := congrArg Iso.hom (iso_eq N.X)
    change (starPullbackIsoStar (f ≫ g)).inv.app M.X = _ at inv_eq
    change (starPullbackIsoStar (f ≫ g)).hom.app N.X = _ at hom_eq
    rw [inv_eq, hom_eq]
    simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc]
    have natural : (P[f ≫ g]).map input ≫ ((pullbackComp f g).app ((★Z).obj N.X)).hom =
        ((pullbackComp f g).app ((★Z).obj M.X)).hom ≫ (P[f]).map ((P[g]).map input) :=
      (pullbackComp f g).hom.naturality input
    rw [reassoc_of% natural]
    simp

end CategoryTheory.Over

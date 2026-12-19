/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctorComparison
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! # Base change of constant internal modules -/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Functor Functor.LaxMonoidal
open scoped CategoryTheory.Obj MonObj AddMonObj RingObj ModObj ModuleObj

namespace CategoryTheory.Over

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [HasPullbacks C]

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory

local instance (X : C) : (Over.star X).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

local notation "★" X => Over.star X
local notation "P[" f "]" => Over.pullback f

/-- Pulling back the constant internal ring and module over `Y` along `f : X ⟶ Y`
identifies them with the constant ring and module over `X`. The module on the target
is read over the source ring using the forward scalar isomorphism. Both carrier maps
are the components of `Over.starPullbackIsoStar f`. -/
def constantModulePullbackIso {X Y : C} (f : X ⟶ Y) (R : CommRingObjCat C)
    (M : ModuleObjCat R.X) :
    let r := (CommRingObjCat.forget₂RingObjCat C).obj R
    let rY := (CommRingObjCat.forget₂RingObjCat (Over Y)).obj ((★Y).mapCommRingObj.obj R)
    Σ e : (P[f].mapCommRingObj.obj ((★Y).mapCommRingObj.obj R)) ≅ ((★X).mapCommRingObj.obj R),
      ((P[f].mapModuleObj rY).obj (((★Y).mapModuleObj r).obj M)) ≅
        (ModuleObjCat.restrictScalars e.hom.hom).obj (((★X).mapModuleObj r).obj M) := by
  let r := (CommRingObjCat.forget₂RingObjCat C).obj R
  let S := ★Y
  let T := ★X
  let P := P[f]
  let rY := (CommRingObjCat.forget₂RingObjCat (Over Y)).obj (S.mapCommRingObj.obj R)
  let R₁ := P.mapCommRingObj.obj (S.mapCommRingObj.obj R)
  let R₂ := T.mapCommRingObj.obj R
  let M₁ : ModuleObjCat R₁.X := (P.mapModuleObj rY).obj ((S.mapModuleObj r).obj M)
  let M₂ : ModuleObjCat R₂.X := (T.mapModuleObj r).obj M
  let e := Over.starPullbackIsoStar f
  let er := e.app R.X
  let em := e.app M.X
  have nullary {A : C} (q : 𝟙_ C ⟶ A) :
      ε P ≫ P.map (ε S ≫ S.map q) = ε (S ⋙ P) ≫ (S ⋙ P).map q := by
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  have binary {A B E : C} (q : A ⊗ B ⟶ E) :
      LaxMonoidal.μ P (S.obj A) (S.obj B) ≫ P.map (LaxMonoidal.μ S A B ≫ S.map q) =
        LaxMonoidal.μ (S ⋙ P) A B ≫ (S ⋙ P).map q := by
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  let flatR := (Functor.mapCommRingObjNatIso e).app R
  letI : IsRingHom (R₁ := R₁.X) (R₂ := R₂.X) er.hom := by
    have h := flatR.hom.isRingHom
    refine { toIsAddMonHom := ⟨?_, ?_⟩, toIsMonHom := ⟨?_, ?_⟩ }
    · change (ε P ≫ P.map (ε S ≫ S.map (AddMonObj.zero (X := R.X)))) ≫ er.hom = _
      rw [nullary]
      exact h.toIsAddMonHom.zero_hom
    · change (LaxMonoidal.μ P _ _ ≫ P.map (LaxMonoidal.μ S _ _ ≫ S.map σ[R.X])) ≫
        er.hom = _
      rw [binary]
      exact h.toIsAddMonHom.add_hom
    · change (ε P ≫ P.map (ε S ≫ S.map (MonObj.one (X := R.X)))) ≫ er.hom = _
      rw [nullary]
      exact h.toIsMonHom.one_hom
    · change (LaxMonoidal.μ P _ _ ≫ P.map (LaxMonoidal.μ S _ _ ≫ S.map μ[R.X])) ≫
        er.hom = _
      rw [binary]
      exact h.toIsMonHom.mul_hom
  letI : IsRingHom (R₁ := R₂.X) (R₂ := R₁.X) er.inv :=
    { toIsAddMonHom := inferInstance, toIsMonHom := inferInstance }
  let scalar : R₁ ≅ R₂ :=
    { hom := ⟨er.hom⟩
      inv := ⟨er.inv⟩
      hom_inv_id := CommRingObjCat.hom_ext er.hom_inv_id
      inv_hom_id := CommRingObjCat.hom_ext er.inv_hom_id }
  let N := (ModuleObjCat.restrictScalars scalar.hom.hom).obj M₂
  let flatM := (Functor.mapModuleObjNatIso e r).app M
  letI : IsModuleObjHom R₁.X (M := M₁.X) (N := N.X) em.hom := by
    have h := flatM.hom.isModuleObjHom
    refine { toIsAddMonHom := ⟨?_, ?_⟩, toIsModHom := ⟨?_⟩ }
    · change (ε P ≫ P.map (ε S ≫ S.map (AddMonObj.zero (X := M.X)))) ≫ em.hom = _
      rw [nullary]
      exact h.toIsAddMonHom.zero_hom
    · change (LaxMonoidal.μ P _ _ ≫ P.map (LaxMonoidal.μ S _ _ ≫ S.map σ[M.X])) ≫
        em.hom = _
      rw [binary]
      exact h.toIsAddMonHom.add_hom
    · change (LaxMonoidal.μ P _ _ ≫ P.map (LaxMonoidal.μ S _ _ ≫ S.map γ[R.X,M.X])) ≫
        em.hom = _
      rw [binary]
      exact h.toIsModHom.smul_hom
  exact ⟨scalar, ModuleObjCat.isoOfCarrier (M := M₁) (N := N) em⟩

end CategoryTheory.Over

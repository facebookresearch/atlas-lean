/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Ordinary categories of modules indexed by internal rings

In a braided Cartesian category `C`, an internal ring object `R` is assigned the ordinary
category `ModuleObjCat R.X`. An internal
ring morphism `f : R ⟶ S` is assigned the additive functor
`restrictScalars f.hom : ModuleObjCat S.X ⥤ ModuleObjCat R.X`.

Writing this assignment as `F`, the specified natural comparisons are
`F(𝟙 R) ≅ 𝟭 (ModuleObjCat R.X)` and `F(f ≫ g) ≅ F(g) ⋙ F(f)`. Their component carrier
maps, forward and inverse, are identities. The associativity and both unit equations include the
ordinary functor associator and unitors and the equality transport of composable ring maps.

Mathlib packages this ring-indexed family as a pseudofunctor from the locally discrete opposite
ring category to `Cat`. Its fibers, functors and natural transformations are ordinary categorical
data.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- In a braided Cartesian category with internal ring `R`, equality transport `h : M = N`
between objects of the ordinary category `ModuleObjCat R` has carrier
`(eqToHom h).hom = eqToHom (congrArg ModuleObjCat.X h)`. -/
@[simp]
lemma eqToHom_hom {R : C} [RingObj R] {M N : Cat.of (ModuleObjCat R)} (h : M = N) :
    (eqToHom h : M ⟶ N).hom = eqToHom (congrArg ModuleObjCat.X h) := by
  subst h
  rfl

-- The coherence proofs pass through `Cat.of` and functors bundled as `Cat.Hom`. Unfold those
-- semireducible wrappers locally when comparing their underlying module morphism types.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For a braided Cartesian category `C`, the pseudofunctor from the locally discrete category
`I = (RingObjCat C)ᵒᵖ` to `Cat` sends `R` to `ModuleObjCat R.unop.X` and
`f : R ⟶ S` to restriction along `f.unop.hom`. Its identity and composition isomorphisms
`u_R : F(𝟙 R) ≅ 𝟭` and `c_f,g : F(f ≫ g) ≅ F(f) ⋙ F(g)` have identity carrier components
in both directions. Equality 2-cells are sent to the induced equality transports. Writing
whiskering with `◁,▷`, the coherence equations for composable `f,g,h` in `I` are
`c_(f≫g),h.hom ≫ c_f,g.hom ▷ F(h) ≫ α.hom ≫ F(f) ◁ c_g,h.inv ≫ c_f,(g≫h).inv = eqToHom`,
`c_(𝟙 R),f.hom ≫ u_R.hom ▷ F(f) ≫ λ.hom = eqToHom`, and
`c_f,(𝟙 S).hom ≫ F(f) ◁ u_S.hom ≫ ρ.hom = eqToHom`, with the equality transports induced by
associativity, left identity and right identity in `I`, respectively. -/
def restrictionDoctrine :
    Pseudofunctor (LocallyDiscrete (RingObjCat C)ᵒᵖ) Cat.{v, max u v} :=
  LocallyDiscrete.mkPseudofunctor
    (fun R ↦ Cat.of (ModuleObjCat R.unop.X))
    (fun f ↦ (restrictScalars f.unop.hom).toCatHom)
    (fun R ↦ Cat.Hom.isoMk (restrictScalarsIdIso R.unop.X))
    (fun f g ↦ Cat.Hom.isoMk (restrictScalarsCompIso g.unop.hom f.unop.hom))
    (by
      intro R₀ R₁ R₂ R₃ f g h
      apply Cat.Hom₂.ext
      ext M
      simp only [Cat.Hom.toNatTrans_comp, Cat.Hom.isoMk_hom,
        Cat.Hom.isoMk_inv, Cat.whiskerRight_toNatTrans,
        Cat.whiskerLeft_toNatTrans, Cat.associator_hom_toNatTrans,
        Cat.Hom₂.eqToHom_toNatTrans, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, NatTrans.comp_app,
        Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app]
      apply hom_ext
      change (Hom.comp _ _).hom = _
      change _ ≫ (Hom.comp _ _).hom = _
      change _ ≫ (_ ≫ (Hom.comp _ _).hom) = _
      change _ ≫ (_ ≫ (_ ≫ (Hom.comp _ _).hom)) = _
      rw [Hom.comp_hom]
      simp only [restrictScalarsCompIso_hom_app_hom,
        restrictScalarsCompIso_inv_app_hom, restrictScalars_map_hom,
        eqToHom_app, eqToHom_hom]
      change 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
      simp)
    (by
      intro R S f
      apply Cat.Hom₂.ext
      ext M
      simp only [Cat.Hom.toNatTrans_comp, Cat.Hom.isoMk_hom,
        Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans,
        Cat.Hom₂.eqToHom_toNatTrans, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, NatTrans.comp_app,
        Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
      apply hom_ext
      change (Hom.comp _ _).hom = _
      change _ ≫ (Hom.comp _ _).hom = _
      rw [Hom.comp_hom]
      simp only [restrictScalarsCompIso_hom_app_hom,
        restrictScalarsIdIso_hom_app_hom, restrictScalars_map_hom,
        eqToHom_app, eqToHom_hom]
      change 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
      simp)
    (by
      intro R S f
      apply Cat.Hom₂.ext
      ext M
      simp only [Cat.Hom.toNatTrans_comp, Cat.Hom.isoMk_hom,
        Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans,
        Cat.Hom₂.eqToHom_toNatTrans, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, NatTrans.comp_app,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app]
      apply hom_ext
      change (Hom.comp _ _).hom = _
      change _ ≫ (Hom.comp _ _).hom = _
      rw [Hom.comp_hom]
      simp only [restrictScalarsCompIso_hom_app_hom,
        restrictScalarsIdIso_hom_app_hom, eqToHom_app, eqToHom_hom]
      change 𝟙 M.X ≫ 𝟙 M.X ≫ 𝟙 M.X = 𝟙 M.X
      simp)

end CategoryTheory.ModuleObjCat

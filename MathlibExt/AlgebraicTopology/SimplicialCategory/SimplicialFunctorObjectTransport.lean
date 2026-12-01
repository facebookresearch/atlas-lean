/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.SimplicialHomCongrFullMaps

/-!
# Transport of enriched functor objects

For an enriched functor `F : C ⟶ D`, a function `b : C → D` and an underlying-category isomorphism
from `F.obj x` to `b x` for every object `x`, conjugating the Hom maps of `F` gives an enriched
functor with object function `b`. Its identities and composition are preserved, and each degreewise
Hom map is the corresponding conjugation by the evaluated object isomorphisms.
-/

noncomputable section
universe u v w
open CategoryTheory MonoidalCategory

namespace SSet
variable {C : Type v} [EnrichedCategory SSet.{u} C]
  {D : Type w} [EnrichedCategory SSet.{u} D]
  (F : EnrichedFunctor SSet.{u} C D) (b : C → D)
  (e : ∀ x, ForgetEnrichment.of SSet.{u} (F.obj x) ≅ ForgetEnrichment.of SSet.{u} (b x))

/-- For an enriched functor `F : C ⟶ D`, a function `b : C → D` and underlying-category
isomorphisms `e x : F.obj x ≅ b x`, the Hom map `F.map x y` followed by the induced Hom
isomorphism from `F.obj x,F.obj y` to `b x,b y`. -/
def transportedHom (x y : C) : (x ⟶[SSet.{u}] y) ⟶ (b x ⟶[SSet.{u}] b y) :=
  F.map x y ≫ (Iso.eHomCongr SSet.{u} (e x) (e y)).hom

/-- For enriched `F`, target-object function `b`, underlying isomorphisms `e x : F.obj x ≅ b x`
and object `x`, the transported Hom map carries the enriched identity at `x` to that at `b x`. -/
theorem transportedHom_identity (x : C) : eId SSet.{u} x ≫ transportedHom F b e x x =
  eId SSet.{u} (b x) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun h => h ≫ (Iso.eHomCongr SSet.{u} (e x) (e x)).hom) (F.map_id x)).trans
      (homCongr_identity D (e x)))

/-- For enriched `F`, target-object function `b`, underlying isomorphisms `e x : F.obj x ≅ b x`
and objects `x,y,z`, the transported Hom maps preserve enriched composition from `x,y,z` to `b
x,b y,b z`. -/
theorem transportedHom_composition (x y z : C) :
    eComp SSet.{u} x y z ≫ transportedHom F b e x z =
      (transportedHom F b e x y ⊗ₘ transportedHom F b e y z) ≫
        eComp SSet.{u} (b x) (b y) (b z) := by
  let Txy : (F.obj x ⟶[SSet.{u}] F.obj y) ⟶ (b x ⟶[SSet.{u}] b y) :=
    (Iso.eHomCongr SSet.{u} (e x) (e y)).hom
  let Tyz : (F.obj y ⟶[SSet.{u}] F.obj z) ⟶ (b y ⟶[SSet.{u}] b z) :=
    (Iso.eHomCongr SSet.{u} (e y) (e z)).hom
  let Txz : (F.obj x ⟶[SSet.{u}] F.obj z) ⟶ (b x ⟶[SSet.{u}] b z) :=
    (Iso.eHomCongr SSet.{u} (e x) (e z)).hom
  have hT : eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z) ≫ Txz =
      (Txy ⊗ₘ Tyz) ≫ eComp SSet.{u} (b x) (b y) (b z) :=
    homCongr_composition D (e x) (e y) (e z)
  apply NatTrans.ext
  funext q
  apply ConcreteCategory.hom_ext
  intro p
  have hF := congrArg (fun h : ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) ⟶
      (F.obj x ⟶[SSet.{u}] F.obj z) => h.app q p) (F.map_comp x y z)
  have hC := congrArg (fun h : ((F.obj x ⟶[SSet.{u}] F.obj y) ⊗
      (F.obj y ⟶[SSet.{u}] F.obj z)) ⟶ (b x ⟶[SSet.{u}] b z) =>
    h.app q ((F.map x y).app q p.1, (F.map y z).app q p.2)) hT
  exact (congrArg (fun h => Txz.app q h) hF).trans hC

/-- For an enriched functor `F : C ⟶ D`, a function `b : C → D` and underlying-category
isomorphisms `e x : F.obj x ≅ b x`, the enriched functor with object map `b` and Hom maps
obtained by conjugating those of `F` with `e`. -/
def transportObjects : EnrichedFunctor SSet.{u} C D where
  obj := b
  map := transportedHom F b e
  map_id := transportedHom_identity F b e
  map_comp := transportedHom_composition F b e

/-- For enriched `F`, target-object function `b`, underlying isomorphisms `e` and objects `x,y`,
the Hom map of `transportObjects F b e` equals `F.map x y ≫ (Iso.eHomCongr SSet (e x) (e
y)).hom`. -/
theorem transportObjects_hom (x y : C) :
    (transportObjects F b e).map x y = F.map x y ≫ (Iso.eHomCongr SSet.{u} (e x) (e y)).hom := rfl

/-- For enriched `F`, target-object function `b`, underlying isomorphisms `e`, degree `q` and a
Hom simplex `h` from `x` to `y`, its transported image is the composite of the evaluated
inverse of `e x`, `(F.map x y).app q h` and the evaluated forward map of `e y`. -/
theorem transportObjects_scalar (q : SimplexCategoryᵒᵖ) (x y : C) (h : (x ⟶[SSet.{u}] y).obj q) :
    ((transportObjects F b e).map x y).app q h =
      (unitScalarFunctor D q).map (e x).inv ≫ (F.map x y).app q h ≫
        (unitScalarFunctor D q).map (e y).hom :=
  homCongr_scalar D q (e x) (e y) ((F.map x y).app q h)

end SSet

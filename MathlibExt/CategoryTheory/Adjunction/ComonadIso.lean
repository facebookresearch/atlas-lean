/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import MathlibExt.CategoryTheory.Comonad.BarResolutionMap

/-!
# Native comonad isomorphisms from adjunction transport

Transporting an adjunction along an actual natural isomorphism of either adjoint gives
an isomorphic induced comonad. The maps are the native whiskered isomorphisms. Counit and
comultiplication compatibility are derived from the actual transported unit/counit and
native naturality, then the existing bar-change functor supplies augmented bar isos.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {L L' : D ⥤ C} {U U' : C ⥤ D} (adj : L ⊣ U)

/-- The actual whiskered functor iso from a natural iso of the left adjoint. -/
def ofNatIsoLeftComonadFunctorIso (e : L ≅ L') :
    (adj.toComonad : C ⥤ C) ≅ ((adj.ofNatIsoLeft e).toComonad : C ⥤ C) :=
  ((CategoryTheory.whiskeringLeft C D C).obj U).mapIso e

/-- The left-adjoint change keeps the original component at U(M). -/
@[simp]
theorem ofNatIsoLeftComonadFunctorIso_hom_app (e : L ≅ L') (M : C) :
    (ofNatIsoLeftComonadFunctorIso adj e).hom.app M = e.hom.app (U.obj M) := rfl

/-- The inverse left-adjoint change keeps the actual inverse component at U(M). -/
@[simp]
theorem ofNatIsoLeftComonadFunctorIso_inv_app (e : L ≅ L') (M : C) :
    (ofNatIsoLeftComonadFunctorIso adj e).inv.app M = e.inv.app (U.obj M) := rfl

/-- The transported left-adjoint counit is compatible with the actual whiskered map. -/
theorem ofNatIsoLeftComonad_counit (e : L ≅ L') (M : C) :
    (ofNatIsoLeftComonadFunctorIso adj e).hom.app M ≫
        (adj.ofNatIsoLeft e).toComonad.ε.app M = adj.toComonad.ε.app M := by
  change e.hom.app (U.obj M) ≫ (e.inv.app (U.obj M) ≫ adj.counit.app M) = adj.counit.app M
  rw [← Category.assoc, (e.app (U.obj M)).hom_inv_id, Category.id_comp]

/-- Actual unit naturality gives the transported left-adjoint comultiplication square. -/
theorem ofNatIsoLeftComonad_comultiplication (e : L ≅ L') (M : C) :
    (ofNatIsoLeftComonadFunctorIso adj e).hom.app M ≫
        (adj.ofNatIsoLeft e).toComonad.δ.app M =
      adj.toComonad.δ.app M ≫
        (ofNatIsoLeftComonadFunctorIso adj e).hom.app (adj.toComonad.obj M) ≫
        (adj.ofNatIsoLeft e).toComonad.map
          ((ofNatIsoLeftComonadFunctorIso adj e).hom.app M) := by
  change e.hom.app (U.obj M) ≫
      L'.map (adj.unit.app (U.obj M) ≫ U.map (e.hom.app (U.obj M))) =
    L.map (adj.unit.app (U.obj M)) ≫ e.hom.app (U.obj (L.obj (U.obj M))) ≫
      L'.map (U.map (e.hom.app (U.obj M)))
  have hn := e.hom.naturality (adj.unit.app (U.obj M))
  rw [L'.map_comp, ← Category.assoc, ← hn, Category.assoc]

/-- Native adjunction transport on the left gives an actual induced comonad iso. -/
def ofNatIsoLeftComonadIso (e : L ≅ L') : adj.toComonad ≅ (adj.ofNatIsoLeft e).toComonad :=
  ComonadIso.mk (ofNatIsoLeftComonadFunctorIso adj e)
    (ofNatIsoLeftComonad_counit adj e) (ofNatIsoLeftComonad_comultiplication adj e)

/-- Its forward comonad component is the actual left-adjoint natural-isomorphism component. -/
@[simp]
theorem ofNatIsoLeftComonadIso_hom_app (e : L ≅ L') (M : C) :
    (ofNatIsoLeftComonadIso adj e).hom.app M = e.hom.app (U.obj M) := rfl

/-- Its inverse comonad component uses the actual inverse left-adjoint map. -/
@[simp]
theorem ofNatIsoLeftComonadIso_inv_app (e : L ≅ L') (M : C) :
    (ofNatIsoLeftComonadIso adj e).inv.app M = e.inv.app (U.obj M) := rfl

/-- The actual whiskered functor iso from a natural iso of the right adjoint. -/
def ofNatIsoRightComonadFunctorIso (e : U ≅ U') :
    (adj.toComonad : C ⥤ C) ≅ ((adj.ofNatIsoRight e).toComonad : C ⥤ C) :=
  ((CategoryTheory.whiskeringRight C D C).obj L).mapIso e

/-- The right-adjoint change is mapped by the given left adjoint. -/
@[simp]
theorem ofNatIsoRightComonadFunctorIso_hom_app (e : U ≅ U') (M : C) :
    (ofNatIsoRightComonadFunctorIso adj e).hom.app M = L.map (e.hom.app M) := rfl

/-- The inverse right-adjoint component is the mapped actual inverse. -/
@[simp]
theorem ofNatIsoRightComonadFunctorIso_inv_app (e : U ≅ U') (M : C) :
    (ofNatIsoRightComonadFunctorIso adj e).inv.app M = L.map (e.inv.app M) := rfl

/-- The transported right-adjoint counit is compatible with its mapped natural iso. -/
theorem ofNatIsoRightComonad_counit (e : U ≅ U') (M : C) :
    (ofNatIsoRightComonadFunctorIso adj e).hom.app M ≫
        (adj.ofNatIsoRight e).toComonad.ε.app M = adj.toComonad.ε.app M := by
  change L.map (e.hom.app M) ≫ (L.map (e.inv.app M) ≫ adj.counit.app M) = adj.counit.app M
  rw [← Category.assoc, ← L.map_comp, (e.app M).hom_inv_id, L.map_id, Category.id_comp]

/-- The native unit and right-adjoint naturality give the comultiplication compatibility. -/
theorem ofNatIsoRightComonad_comultiplication (e : U ≅ U') (M : C) :
    (ofNatIsoRightComonadFunctorIso adj e).hom.app M ≫
        (adj.ofNatIsoRight e).toComonad.δ.app M =
      adj.toComonad.δ.app M ≫
        (ofNatIsoRightComonadFunctorIso adj e).hom.app (adj.toComonad.obj M) ≫
        (adj.ofNatIsoRight e).toComonad.map
          ((ofNatIsoRightComonadFunctorIso adj e).hom.app M) := by
  change L.map (e.hom.app M) ≫
      L.map (adj.unit.app (U'.obj M) ≫ e.hom.app (L.obj (U'.obj M))) =
    L.map (adj.unit.app (U.obj M)) ≫ L.map (e.hom.app (L.obj (U.obj M))) ≫
      L.map (U'.map (L.map (e.hom.app M)))
  rw [← L.map_comp, ← L.map_comp, ← L.map_comp]
  apply congrArg L.map
  have hu := adj.unit_naturality (e.hom.app M)
  have hn := e.hom.naturality (L.map (e.hom.app M))
  rw [← Category.assoc, ← hu, Category.assoc, hn]

/-- Native adjunction transport on the right gives an actual induced comonad iso. -/
def ofNatIsoRightComonadIso (e : U ≅ U') : adj.toComonad ≅ (adj.ofNatIsoRight e).toComonad :=
  ComonadIso.mk (ofNatIsoRightComonadFunctorIso adj e)
    (ofNatIsoRightComonad_counit adj e) (ofNatIsoRightComonad_comultiplication adj e)

/-- The forward comonad component is the mapped actual right-adjoint isomorphism. -/
@[simp]
theorem ofNatIsoRightComonadIso_hom_app (e : U ≅ U') (M : C) :
    (ofNatIsoRightComonadIso adj e).hom.app M = L.map (e.hom.app M) := rfl

/-- The inverse comonad component is the mapped actual right-adjoint inverse. -/
@[simp]
theorem ofNatIsoRightComonadIso_inv_app (e : U ≅ U') (M : C) :
    (ofNatIsoRightComonadIso adj e).inv.app M = L.map (e.inv.app M) := rfl

/-- The existing bar functor sends the actual left-adjoint comonad iso to augmented bars. -/
def ofNatIsoLeftResolutionIso (e : L ≅ L') (M : C) :
    Comonad.resolutionAugmented adj.toComonad M ≅
      Comonad.resolutionAugmented (adj.ofNatIsoLeft e).toComonad M :=
  Comonad.resolutionIso (ofNatIsoLeftComonadIso adj e) M

/-- The existing bar functor sends the actual right-adjoint comonad iso to augmented bars. -/
def ofNatIsoRightResolutionIso (e : U ≅ U') (M : C) :
    Comonad.resolutionAugmented adj.toComonad M ≅
      Comonad.resolutionAugmented (adj.ofNatIsoRight e).toComonad M :=
  Comonad.resolutionIso (ofNatIsoRightComonadIso adj e) M

/-- The two native adjunction transports commute, by naturality of the right-adjoint iso. -/
theorem ofNatIsoLeftRight_eq (eL : L ≅ L') (eU : U ≅ U') :
    (adj.ofNatIsoLeft eL).ofNatIsoRight eU = (adj.ofNatIsoRight eU).ofNatIsoLeft eL := by
  apply Adjunction.ext
  apply NatTrans.ext
  funext X
  change (adj.unit.app X ≫ U.map (eL.hom.app X)) ≫ eU.hom.app (L'.obj X) =
    (adj.unit.app X ≫ eU.hom.app (L.obj X)) ≫ U'.map (eL.hom.app X)
  simpa only [Category.assoc] using
    congrArg (fun f => adj.unit.app X ≫ f) (eU.hom.naturality (eL.hom.app X))

/-- The actual unit after changing both adjoints keeps both transported components. -/
theorem ofNatIsoLeftRight_unit_app (eL : L ≅ L') (eU : U ≅ U') (X : D) :
    ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).unit.app X =
      (adj.unit.app X ≫ U.map (eL.hom.app X)) ≫ eU.hom.app (L'.obj X) := rfl

/-- The actual counit after changing both adjoints uses the two inverse components. -/
theorem ofNatIsoLeftRight_counit_app (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).counit.app M =
      L'.map (eU.inv.app M) ≫ (eL.inv.app (U.obj M) ≫ adj.counit.app M) := rfl

/-- Naturality identifies the other order of the actual counit transport. -/
theorem ofNatIsoLeftRight_counit_app_alternative (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).counit.app M =
      eL.inv.app (U'.obj M) ≫ (L.map (eU.inv.app M) ≫ adj.counit.app M) := by
  rw [ofNatIsoLeftRight_counit_app]
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ adj.counit.app M) (eL.inv.naturality (eU.inv.app M))

/-- Changing both adjoints gives the composite of the two actual induced comonad isos. -/
def ofNatIsoBothComonadIso (eL : L ≅ L') (eU : U ≅ U') :
    adj.toComonad ≅ ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).toComonad :=
  ofNatIsoLeftComonadIso adj eL ≪≫ ofNatIsoRightComonadIso (adj.ofNatIsoLeft eL) eU

/-- The forward component records the left change followed by the mapped right change. -/
@[simp]
theorem ofNatIsoBothComonadIso_hom_app (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothComonadIso adj eL eU).hom.app M =
      eL.hom.app (U.obj M) ≫ L'.map (eU.hom.app M) := rfl

/-- The inverse reverses those two actual changes. -/
@[simp]
theorem ofNatIsoBothComonadIso_inv_app (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothComonadIso adj eL eU).inv.app M =
      L'.map (eU.inv.app M) ≫ eL.inv.app (U.obj M) := rfl

/-- The other forward order is the same actual component, by left-iso naturality. -/
theorem ofNatIsoBothComonadIso_hom_app_alternative (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothComonadIso adj eL eU).hom.app M =
      L.map (eU.hom.app M) ≫ eL.hom.app (U'.obj M) :=
  (eL.hom.naturality (eU.hom.app M)).symm

/-- The other inverse order follows from the actual inverse-iso naturality. -/
theorem ofNatIsoBothComonadIso_inv_app_alternative (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothComonadIso adj eL eU).inv.app M =
      eL.inv.app (U'.obj M) ≫ L.map (eU.inv.app M) :=
  eL.inv.naturality (eU.inv.app M)

/-- Both native transport orders induce identical forward maps on the underlying objects. -/
theorem ofNatIsoBothComonadIso_hom_app_commute (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothComonadIso adj eL eU).hom.app M =
      (ofNatIsoRightComonadIso adj eU ≪≫
        ofNatIsoLeftComonadIso (adj.ofNatIsoRight eU) eL).hom.app M :=
  ofNatIsoBothComonadIso_hom_app_alternative adj eL eU M

/-- The combined comonad change respects the actual combined counit. -/
@[reassoc]
theorem ofNatIsoBothComonadIso_counit (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothComonadIso adj eL eU).hom.app M ≫
        ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).counit.app M = adj.counit.app M :=
  (ofNatIsoBothComonadIso adj eL eU).hom.app_ε M

/-- The canonical augmented bar iso for simultaneous changes of both adjoints. -/
def ofNatIsoBothResolutionIso (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    Comonad.resolutionAugmented adj.toComonad M ≅
      Comonad.resolutionAugmented ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).toComonad M :=
  Comonad.resolutionIso (ofNatIsoBothComonadIso adj eL eU) M

/-- The augmented point of the combined bar isomorphism is still the actual identity. -/
@[simp]
theorem ofNatIsoBothResolutionIso_hom_right (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothResolutionIso adj eL eU M).hom.right = 𝟙 M :=
  Comonad.resolutionChange_right _ _

/-- Every bar degree uses the existing power map of the combined comonad morphism. -/
theorem ofNatIsoBothResolutionIso_hom_left_app (eL : L ≅ L') (eU : U ≅ U') (M : C) (n : ℕ) :
    (ofNatIsoBothResolutionIso adj eL eU M).hom.left.app
        (Opposite.op (SimplexCategory.mk n)) =
      (Comonad.powerMap (ofNatIsoBothComonadIso adj eL eU).hom (n + 1)).app M :=
  Comonad.resolutionChange_left_app _ _ _

/-- In degree zero the combined bar map has the two independently given components. -/
theorem ofNatIsoBothResolutionIso_hom_left_app_zero (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    (ofNatIsoBothResolutionIso adj eL eU M).hom.left.app
        (Opposite.op (SimplexCategory.mk 0)) =
      eL.hom.app (U.obj M) ≫ L'.map (eU.hom.app M) := by
  calc
    _ = (Comonad.powerMap (ofNatIsoBothComonadIso adj eL eU).hom 1).app M :=
      ofNatIsoBothResolutionIso_hom_left_app adj eL eU M 0
    _ = (ofNatIsoBothComonadIso adj eL eU).hom.app M := Comonad.powerMap_one_app _ _
    _ = _ := ofNatIsoBothComonadIso_hom_app adj eL eU M

/-- The combined augmented bar map commutes with every actual module/object map. -/
@[reassoc]
theorem ofNatIsoBothResolutionIso_naturality
    (eL : L ≅ L') (eU : U ≅ U') {M N : C} (f : M ⟶ N) :
    (ofNatIsoBothResolutionIso adj eL eU M).hom ≫
        Comonad.resolutionHom ((adj.ofNatIsoLeft eL).ofNatIsoRight eU).toComonad f =
      Comonad.resolutionHom adj.toComonad f ≫
        (ofNatIsoBothResolutionIso adj eL eU N).hom :=
  Comonad.resolutionChange_naturality _ f

/-- The combined augmented bar iso is exactly the composite of the two adjoint-change bars. -/
theorem ofNatIsoBothResolutionIso_trans (eL : L ≅ L') (eU : U ≅ U') (M : C) :
    ofNatIsoBothResolutionIso adj eL eU M =
      ofNatIsoLeftResolutionIso adj eL M ≪≫
        ofNatIsoRightResolutionIso (adj.ofNatIsoLeft eL) eU M :=
  Comonad.resolutionIso_trans _ _ M

end CategoryTheory.Adjunction

end

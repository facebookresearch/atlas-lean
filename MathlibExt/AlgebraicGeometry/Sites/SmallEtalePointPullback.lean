/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientPoints
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageAdjunction
public import MathlibExt.CategoryTheory.Sites.Point.SkyscraperUnit
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Geometric stalks and inverse image on small étale sites

The pullback universal property identifies the geometric fibers before any
comparison of sheaves. Reindexing the native product functor then identifies
direct images of skyscraper sheaves. The inverse-image stalk comparison
follows from the two actual adjunctions and uniqueness of their left adjoints.
All abelian coefficients retain the universe `max u w`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u uA vA

namespace AlgebraicGeometry.Scheme

/-- The geometric fiber of a base-change object is the geometric fiber over
the image point, by the native map/pullback adjunction on over categories. -/
def smallEtaleGeometricFiberEquiv {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (V : Y.Etale) :
    (pointSmallEtale s).fiber.obj ((smallEtaleBaseChange f).obj V) ≃
      (pointSmallEtale (s ≫ f)).fiber.obj V :=
  ((Over.mapPullbackAdj f).homEquiv (Over.mk s) ((Etale.forget Y).obj V)).symm

/-- The geometric fiber equivalence is natural in the actual étale morphism. -/
theorem smallEtaleGeometricFiberEquiv_naturality
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) {V W : Y.Etale} (g : V ⟶ W)
    (x : (pointSmallEtale s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    smallEtaleGeometricFiberEquiv f s W
        ((pointSmallEtale s).fiber.map ((smallEtaleBaseChange f).map g) x) =
      (pointSmallEtale (s ≫ f)).fiber.map g (smallEtaleGeometricFiberEquiv f s V x) := by
  exact (Over.mapPullbackAdj f).homEquiv_naturality_right_symm x ((Etale.forget Y).map g)

/-- The same geometric fiber equivalence at the independent coefficient
universe, with only its type-level lift changed. -/
def smallEtaleCoefficientFiberIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleBaseChange f ⋙ (coefficientPointSmallEtale.{w} s).fiber ≅
      (coefficientPointSmallEtale.{w} (s ≫ f)).fiber :=
  NatIso.ofComponents
    (fun V ↦ (Equiv.ulift.trans
      ((smallEtaleGeometricFiberEquiv f s V).trans Equiv.ulift.symm)).toIso)
    (fun {V W} g ↦ by
      ext x
      apply ULift.ext
      exact smallEtaleGeometricFiberEquiv_naturality f s g x.down)

/-- The lifted fiber comparison applies the actual over-category
hom-equivalence and lifts its value. -/
theorem smallEtaleCoefficientFiberIso_hom_app.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (V : Y.Etale) (x : (coefficientPointSmallEtale.{w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    (smallEtaleCoefficientFiberIso.{w} f s).hom.app V x =
      ULift.up (smallEtaleGeometricFiberEquiv f s V x.down) := rfl

/-- Direct image of a skyscraper is the skyscraper at the image geometric
point. Its products are reindexed by the geometric fiber equivalence. -/
def smallEtaleSkyscraperDirectImageIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] :
    (coefficientPointSmallEtale.{w} s).skyscraperSheafFunctor (A := A) ⋙
        (smallEtaleBaseChange f).sheafPushforwardContinuous A
          Y.smallEtaleTopology X.smallEtaleTopology ≅
      (coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafFunctor (A := A) := by
  let Π : Type (max u w)ᵒᵖ ⥤ A ⥤ A := (piConst (C := A)).flip
  let E := isoWhiskerRight (smallEtaleCoefficientFiberIso.{w} f s).op Π
  let FF := fullyFaithfulSheafToPresheaf Y.smallEtaleTopology A
  exact (FF.whiskeringRight A).preimageIso
    ((Functor.flipFunctor Y.Etaleᵒᵖ A A).mapIso E)

/-- The direct-image skyscraper comparison reindexes a product coordinate
by the actual geometric-fiber equivalence. -/
@[reassoc]
theorem smallEtaleSkyscraperDirectImageIso_hom_app_π.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] (M : A) (V : Y.Etale)
    (x : (coefficientPointSmallEtale.{w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleSkyscraperDirectImageIso.{w} f s A).hom.app M).hom.app (op V) ≫
        Pi.π (fun (_ : (coefficientPointSmallEtale.{w} (s ≫ f)).fiber.obj V) ↦ M)
          ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x) =
      Pi.π (fun (_ : (coefficientPointSmallEtale.{w} s).fiber.obj
        ((smallEtaleBaseChange f).obj V)) ↦ M) x := by
  let Π : Type (max u w)ᵒᵖ ⥤ A ⥤ A := (piConst (C := A)).flip
  let E := isoWhiskerRight (smallEtaleCoefficientFiberIso.{w} f s).op Π
  let FF := fullyFaithfulSheafToPresheaf Y.smallEtaleTopology A
  have h := (FF.whiskeringRight A).map_preimage
    ((Functor.flipFunctor Y.Etaleᵒᵖ A A).mapIso E).hom
  have hV := NatTrans.congr_app (NatTrans.congr_app h M) (op V)
  change ((smallEtaleSkyscraperDirectImageIso.{w} f s A).hom.app M).hom.app (op V) =
    Pi.map' ((smallEtaleCoefficientFiberIso.{w} f s).inv.app V) (fun _ ↦ 𝟙 M) at hV
  have he : (smallEtaleCoefficientFiberIso.{w} f s).inv.app V
      ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x) = x := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom
        ((smallEtaleCoefficientFiberIso.{w} f s).hom_inv_id_app V) x
  rw [hV, Pi.map'_comp_π, Category.comp_id, he]

/-- The inverse skyscraper comparison reads the corresponding coordinate
over the image geometric point. -/
@[reassoc]
theorem smallEtaleSkyscraperDirectImageIso_inv_app_π.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] (M : A) (V : Y.Etale)
    (x : (coefficientPointSmallEtale.{w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleSkyscraperDirectImageIso.{w} f s A).inv.app M).hom.app (op V) ≫
        Pi.π (fun (_ : (coefficientPointSmallEtale.{w} s).fiber.obj
          ((smallEtaleBaseChange f).obj V)) ↦ M) x =
      Pi.π (fun (_ : (coefficientPointSmallEtale.{w} (s ≫ f)).fiber.obj V) ↦ M)
        ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x) := by
  let e := smallEtaleSkyscraperDirectImageIso.{w} f s A
  have hi : (e.inv.app M).hom.app (op V) ≫ (e.hom.app M).hom.app (op V) = 𝟙 _ := by
    have h := congrArg
      (fun a : (coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheaf M ⟶
        (coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheaf M ↦
          a.hom.app (op V)) (e.inv_hom_id_app M)
    exact h
  have h := congrArg (fun a ↦ (e.inv.app M).hom.app (op V) ≫ a)
    (smallEtaleSkyscraperDirectImageIso_hom_app_π.{w} f s A M V x)
  rw [← Category.assoc, hi, Category.id_comp] at h
  exact h.symm

namespace DerivedSections

/-- The inverse-image/skyscraper map is the actual adjoint transpose
of the geometric reindexing of the direct-image skyscraper. -/
def smallEtaleSkyscraperInverseImageMap.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImageAbelian.{w} f).obj
        ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheaf M) ⟶
      (coefficientPointSmallEtale.{w} s).skyscraperSheaf M :=
  ((smallEtaleInverseImageAbelianAdj.{w} f).homEquiv _ _).symm
    ((smallEtaleSkyscraperDirectImageIso.{w} f s AddCommGrpCat.{max u w}).inv.app M)

/-- The actual inverse-image unit followed by the direct image of this
transpose is the inverse geometric-skyscraper comparison. -/
@[reassoc]
theorem smallEtaleSkyscraperInverseImageMap_unit_fac.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImageAbelianAdj.{w} f).unit.app
        ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheaf M) ≫
        (smallEtaleDirectImageAbelian.{w} f).map
          (smallEtaleSkyscraperInverseImageMap.{w} f s M) =
      (smallEtaleSkyscraperDirectImageIso.{w} f s AddCommGrpCat.{max u w}).inv.app M := by
  simpa only [smallEtaleSkyscraperInverseImageMap, Adjunction.homEquiv_apply] using
    ((smallEtaleInverseImageAbelianAdj.{w} f).homEquiv _ _).apply_symm_apply
      ((smallEtaleSkyscraperDirectImageIso.{w} f s AddCommGrpCat.{max u w}).inv.app M)

/-- The adjoint skyscraper map commutes with actual coefficient morphisms. -/
@[reassoc]
theorem smallEtaleSkyscraperInverseImageMap_naturality.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    {M N : AddCommGrpCat.{max u w}} (g : M ⟶ N) :
    (smallEtaleInverseImageAbelian.{w} f).map
        ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafFunctor.map g) ≫
        smallEtaleSkyscraperInverseImageMap.{w} f s N =
      smallEtaleSkyscraperInverseImageMap.{w} f s M ≫
        (coefficientPointSmallEtale.{w} s).skyscraperSheafFunctor.map g := by
  apply ((smallEtaleInverseImageAbelianAdj.{w} f).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    smallEtaleSkyscraperInverseImageMap, Equiv.apply_symm_apply]
  exact (smallEtaleSkyscraperDirectImageIso.{w} f s AddCommGrpCat.{max u w}).inv.naturality g

/-- Inverse image followed by the geometric stalk is left adjoint to the
skyscraper at the image point, through the actual direct-image comparison. -/
def smallEtaleInverseImageStalkAdj.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleInverseImageAbelian.{w} f ⋙
        (coefficientPointSmallEtale.{w} s).sheafFiber
          (A := AddCommGrpCat.{max u w}) ⊣
      (coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafFunctor
        (A := AddCommGrpCat.{max u w}) :=
  ((smallEtaleInverseImageAbelianAdj.{w} f).comp
    ((coefficientPointSmallEtale.{w} s).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))).ofNatIsoRight
    (smallEtaleSkyscraperDirectImageIso.{w} f s AddCommGrpCat.{max u w})

/-- The stalk of inverse image is the original stalk at the image geometric
point, obtained from the actual inverse-image and skyscraper adjunctions. -/
def smallEtaleInverseImageStalkIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleInverseImageAbelian.{w} f ⋙
        (coefficientPointSmallEtale.{w} s).sheafFiber
          (A := AddCommGrpCat.{max u w}) ≅
      (coefficientPointSmallEtale.{w} (s ≫ f)).sheafFiber
        (A := AddCommGrpCat.{max u w}) :=
  (smallEtaleInverseImageStalkAdj.{w} f s).
    leftAdjointUniq
      ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafAdjunction
        (A := AddCommGrpCat.{max u w}))

/-- The stalk comparison carries the unit of the actual composed
inverse-image/stalk adjunction to the native stalk unit at the image point. -/
@[reassoc]
theorem smallEtaleInverseImageStalkIso_unit.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    (smallEtaleInverseImageStalkAdj.{w} f s).unit ≫
        whiskerRight (smallEtaleInverseImageStalkIso.{w} f s).hom
          ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafFunctor
            (A := AddCommGrpCat.{max u w})) =
      ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafAdjunction
        (A := AddCommGrpCat.{max u w})).unit :=
  Adjunction.unit_leftAdjointUniq_hom
    (smallEtaleInverseImageStalkAdj.{w} f s)
    ((coefficientPointSmallEtale.{w} (s ≫ f)).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))

/-- The inverse-image unit sends a raw section to the same geometric
stalk representative under the earned stalk comparison. -/
@[reassoc]
theorem smallEtaleInverseImageStalkIso_toPresheafFiber.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (V : Y.Etale)
    (x : (coefficientPointSmallEtale.{w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleInverseImageAbelianAdj.{w} f).unit.app F).hom.app (op V) ≫
        (coefficientPointSmallEtale.{w} s).toPresheafFiber
          ((smallEtaleBaseChange f).obj V) x
          ((smallEtaleInverseImageAbelian.{w} f).obj F).obj ≫
        (smallEtaleInverseImageStalkIso.{w} f s).hom.app F =
      (coefficientPointSmallEtale.{w} (s ≫ f)).toPresheafFiber V
        ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x) F.obj := by
  let L := smallEtaleInverseImageAbelian.{w} f
  let Φ := coefficientPointSmallEtale.{w} s
  let Ψ := coefficientPointSmallEtale.{w} (s ≫ f)
  let e := smallEtaleInverseImageStalkIso.{w} f s
  let a := smallEtaleInverseImageAbelianAdj.{w} f
  let b := Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let c := Ψ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let q := smallEtaleSkyscraperDirectImageIso.{w} f s AddCommGrpCat.{max u w}
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (smallEtaleInverseImageStalkAdj.{w} f s) c F
  have hh : a.homEquiv F _ (b.homEquiv (L.obj F) _ (e.hom.app F)) ≫
      q.hom.app (Ψ.sheafFiber.obj F) = c.unit.app F := by
    simpa only [smallEtaleInverseImageStalkAdj,
      Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv,
      Equiv.trans_apply] using h
  change (a.unit.app F ≫ (smallEtaleDirectImageAbelian.{w} f).map
    (b.homEquiv (L.obj F) _ (e.hom.app F))) ≫
      q.hom.app (Ψ.sheafFiber.obj F) = c.unit.app F at hh
  have hp := congrArg
    (fun k : F ⟶ Ψ.skyscraperSheaf (Ψ.sheafFiber.obj F) ↦
      k.hom.app (op V) ≫
        Pi.π (fun (_ : Ψ.fiber.obj V) ↦ Ψ.sheafFiber.obj F)
          ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x)) hh
  change (((a.unit.app F).hom.app (op V) ≫
    (b.homEquiv (L.obj F) _ (e.hom.app F)).hom.app
      (op ((smallEtaleBaseChange f).obj V))) ≫
        (q.hom.app (Ψ.sheafFiber.obj F)).hom.app (op V)) ≫
      Pi.π (fun (_ : Ψ.fiber.obj V) ↦ Ψ.sheafFiber.obj F)
        ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x) =
    (c.unit.app F).hom.app (op V) ≫
      Pi.π (fun (_ : Ψ.fiber.obj V) ↦ Ψ.sheafFiber.obj F)
        ((smallEtaleCoefficientFiberIso.{w} f s).hom.app V x) at hp
  simp only [Category.assoc] at hp
  rw [smallEtaleSkyscraperDirectImageIso_hom_app_π,
    Φ.skyscraperSheafAdjunction_homEquiv_app_π,
    Ψ.skyscraperSheafAdjunction_unit_app_π] at hp
  exact hp

end DerivedSections

end AlgebraicGeometry.Scheme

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

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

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
    smallEtaleBaseChange f ⋙ (coefficientPointSmallEtale.{u, w} s).fiber ≅
      (coefficientPointSmallEtale.{u, w} (s ≫ f)).fiber :=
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
    (V : Y.Etale) (x : (coefficientPointSmallEtale.{u, w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    (smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x =
      ULift.up (smallEtaleGeometricFiberEquiv f s V x.down) := rfl

/-- Direct image of a skyscraper is the skyscraper at the image geometric
point. Its products are reindexed by the geometric fiber equivalence. -/
def smallEtaleSkyscraperDirectImageIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] :
    (coefficientPointSmallEtale.{u, w} s).skyscraperSheafFunctor (A := A) ⋙
        (smallEtaleBaseChange f).sheafPushforwardContinuous A
          Y.smallEtaleTopology X.smallEtaleTopology ≅
      (coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafFunctor (A := A) := by
  let productFunctor : Type (max u w)ᵒᵖ ⥤ A ⥤ A := (piConst (C := A)).flip
  let E := isoWhiskerRight
    (NatIso.op (smallEtaleCoefficientFiberIso.{u, w} f s)).symm productFunctor
  let FF := fullyFaithfulSheafToPresheaf Y.smallEtaleTopology A
  exact (FF.whiskeringRight A).preimageIso
    ((CategoryTheory.flipFunctor Y.Etaleᵒᵖ A A).mapIso E)

/-- The direct-image skyscraper comparison reindexes a product coordinate
by the actual geometric-fiber equivalence. -/
@[reassoc]
theorem smallEtaleSkyscraperDirectImageIso_hom_app_π.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] (M : A) (V : Y.Etale)
    (x : (coefficientPointSmallEtale.{u, w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A).hom.app M).hom.app (op V) ≫
        Pi.π (fun (_ : (coefficientPointSmallEtale.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
          ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) =
      Pi.π (fun (_ : (coefficientPointSmallEtale.{u, w} s).fiber.obj
        ((smallEtaleBaseChange f).obj V)) ↦ M) x := by
  let productFunctor : Type (max u w)ᵒᵖ ⥤ A ⥤ A := (piConst (C := A)).flip
  let E := isoWhiskerRight
    (NatIso.op (smallEtaleCoefficientFiberIso.{u, w} f s)).symm productFunctor
  let FF := fullyFaithfulSheafToPresheaf Y.smallEtaleTopology A
  have h := (FF.whiskeringRight A).map_preimage
    (X := (coefficientPointSmallEtale.{u, w} s).skyscraperSheafFunctor (A := A) ⋙
      (smallEtaleBaseChange f).sheafPushforwardContinuous A
        Y.smallEtaleTopology X.smallEtaleTopology)
    (Y := (coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafFunctor (A := A))
    ((CategoryTheory.flipFunctor Y.Etaleᵒᵖ A A).mapIso E).hom
  have hV := NatTrans.congr_app (NatTrans.congr_app h M) (op V)
  change ((smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A).hom.app M).hom.app (op V) =
    Pi.map' ((smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V) (fun _ ↦ 𝟙 M) at hV
  have he : (smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) = x := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom_inv_id_app V) x
  have hπ := Pi.map'_comp_π
    (f := fun (_ : (coefficientPointSmallEtale.{u, w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) ↦ M)
    (g := fun (_ : (coefficientPointSmallEtale.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
    ((smallEtaleCoefficientFiberIso.{u, w} f s).inv.app V) (fun _ ↦ 𝟙 M)
    ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have hmap := congrArg
    (fun k ↦ k ≫ Pi.π
      (fun (_ : (coefficientPointSmallEtale.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)) hV
  have hindex := congrArg
    (fun z ↦ Pi.π (fun (_ : (coefficientPointSmallEtale.{u, w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) ↦ M) z ≫ 𝟙 M) he
  exact hmap.trans (hπ.trans (hindex.trans (Category.comp_id _)))

/-- The inverse skyscraper comparison reads the corresponding coordinate
over the image geometric point. -/
@[reassoc]
theorem smallEtaleSkyscraperDirectImageIso_inv_app_π.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (A : Type uA) [Category.{vA} A] [HasProducts.{max u w} A]
    [HasColimitsOfSize.{max u w, max u w} A] (M : A) (V : Y.Etale)
    (x : (coefficientPointSmallEtale.{u, w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A).inv.app M).hom.app (op V) ≫
        Pi.π (fun (_ : (coefficientPointSmallEtale.{u, w} s).fiber.obj
          ((smallEtaleBaseChange f).obj V)) ↦ M) x =
      Pi.π (fun (_ : (coefficientPointSmallEtale.{u, w} (s ≫ f)).fiber.obj V) ↦ M)
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) := by
  let e := smallEtaleSkyscraperDirectImageIso.{u, uA, vA, w} f s A
  let i : ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperPresheaf M).obj (op V) ⟶
      ((coefficientPointSmallEtale.{u, w} s).skyscraperPresheaf M).obj
        (op ((smallEtaleBaseChange f).obj V)) := (e.inv.app M).hom.app (op V)
  let j : ((coefficientPointSmallEtale.{u, w} s).skyscraperPresheaf M).obj
      (op ((smallEtaleBaseChange f).obj V)) ⟶
      ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperPresheaf M).obj (op V) :=
    (e.hom.app M).hom.app (op V)
  let p : ((coefficientPointSmallEtale.{u, w} s).skyscraperPresheaf M).obj
      (op ((smallEtaleBaseChange f).obj V)) ⟶ M := Pi.π _ x
  let π : ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperPresheaf M).obj (op V) ⟶ M :=
    Pi.π _ ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have hi : i ≫ j = 𝟙 _ := by
    have h := congrArg
      (fun a : (coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheaf M ⟶
        (coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheaf M ↦
          a.hom.app (op V)) (e.inv_hom_id_app M)
    exact h
  have h : j ≫ π = p :=
    smallEtaleSkyscraperDirectImageIso_hom_app_π.{u, uA, vA, w} f s A M V x
  change i ≫ p = π
  calc
    i ≫ p = i ≫ (j ≫ π) := congrArg (fun a ↦ i ≫ a) h.symm
    _ = (i ≫ j) ≫ π := (Category.assoc i j π).symm
    _ = π := by rw [hi]; exact Category.id_comp π

namespace DerivedSections

/-- The inverse-image/skyscraper map is the actual adjoint transpose
of the geometric reindexing of the direct-image skyscraper. -/
def smallEtaleSkyscraperInverseImageMap.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImageAbelian.{u, w} f).obj
        ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheaf M) ⟶
      (coefficientPointSmallEtale.{u, w} s).skyscraperSheaf M :=
  ((smallEtaleInverseImageAbelianAdj.{u, w} f).homEquiv _ _).symm
    ((smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
      f s AddCommGrpCat.{max u w}).inv.app M)

/-- The actual inverse-image unit followed by the direct image of this
transpose is the inverse geometric-skyscraper comparison. -/
@[reassoc]
theorem smallEtaleSkyscraperInverseImageMap_unit_fac.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) (M : AddCommGrpCat.{max u w}) :
    (smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
        ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheaf M) ≫
        (smallEtaleDirectImageAbelian.{u, w} f).map
          (smallEtaleSkyscraperInverseImageMap.{u, w} f s M) =
      (smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
        f s AddCommGrpCat.{max u w}).inv.app M := by
  simpa only [smallEtaleSkyscraperInverseImageMap, Adjunction.homEquiv_apply] using
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).homEquiv _ _).apply_symm_apply
      ((smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
        f s AddCommGrpCat.{max u w}).inv.app M)

/-- The adjoint skyscraper map commutes with actual coefficient morphisms. -/
@[reassoc]
theorem smallEtaleSkyscraperInverseImageMap_naturality.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    {M N : AddCommGrpCat.{max u w}} (g : M ⟶ N) :
    (smallEtaleInverseImageAbelian.{u, w} f).map
        ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafFunctor.map g) ≫
        smallEtaleSkyscraperInverseImageMap.{u, w} f s N =
      smallEtaleSkyscraperInverseImageMap.{u, w} f s M ≫
        (coefficientPointSmallEtale.{u, w} s).skyscraperSheafFunctor.map g := by
  dsimp only [smallEtaleSkyscraperInverseImageMap]
  let q := smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
    f s AddCommGrpCat.{max u w}
  exact (smallEtaleInverseImageAbelianAdj.{u, w} f).homEquiv_naturality_right_square
    ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafFunctor.map g)
    (q.inv.app N) (q.inv.app M)
    ((coefficientPointSmallEtale.{u, w} s).skyscraperSheafFunctor.map g)
    (q.inv.naturality g)

/-- Inverse image followed by the geometric stalk is left adjoint to the
skyscraper at the image point, through the actual direct-image comparison. -/
def smallEtaleInverseImageStalkAdj.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleInverseImageAbelian.{u, w} f ⋙
        (coefficientPointSmallEtale.{u, w} s).sheafFiber
          (A := AddCommGrpCat.{max u w}) ⊣
      (coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafFunctor
        (A := AddCommGrpCat.{max u w}) :=
  ((smallEtaleInverseImageAbelianAdj.{u, w} f).comp
    ((coefficientPointSmallEtale.{u, w} s).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))).ofNatIsoRight
    (smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
      f s AddCommGrpCat.{max u w})

/-- The stalk of inverse image is the original stalk at the image geometric
point, obtained from the actual inverse-image and skyscraper adjunctions. -/
def smallEtaleInverseImageStalkIso.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    smallEtaleInverseImageAbelian.{u, w} f ⋙
        (coefficientPointSmallEtale.{u, w} s).sheafFiber
          (A := AddCommGrpCat.{max u w}) ≅
      (coefficientPointSmallEtale.{u, w} (s ≫ f)).sheafFiber
        (A := AddCommGrpCat.{max u w}) :=
  Adjunction.leftAdjointUniq
    (smallEtaleInverseImageStalkAdj.{u, w} f s)
    ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))

/-- The stalk comparison carries the unit of the actual composed
inverse-image/stalk adjunction to the native stalk unit at the image point. -/
@[reassoc]
theorem smallEtaleInverseImageStalkIso_unit.{w} {X Y : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X) :
    (smallEtaleInverseImageStalkAdj.{u, w} f s).unit ≫
        whiskerRight (smallEtaleInverseImageStalkIso.{u, w} f s).hom
          ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafFunctor
            (A := AddCommGrpCat.{max u w})) =
      ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafAdjunction
        (A := AddCommGrpCat.{max u w})).unit :=
  Adjunction.unit_leftAdjointUniq_hom
    (smallEtaleInverseImageStalkAdj.{u, w} f s)
    ((coefficientPointSmallEtale.{u, w} (s ≫ f)).skyscraperSheafAdjunction
      (A := AddCommGrpCat.{max u w}))

/-- The inverse-image unit sends a raw section to the same geometric
stalk representative under the earned stalk comparison. -/
@[reassoc]
theorem smallEtaleInverseImageStalkIso_toPresheafFiber.{w}
    {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{max u w}) (V : Y.Etale)
    (x : (coefficientPointSmallEtale.{u, w} s).fiber.obj
      ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app F).hom.app (op V) ≫
        (coefficientPointSmallEtale.{u, w} s).toPresheafFiber
          ((smallEtaleBaseChange f).obj V) x
          ((smallEtaleInverseImageAbelian.{u, w} f).obj F).obj ≫
        (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app F =
      (coefficientPointSmallEtale.{u, w} (s ≫ f)).toPresheafFiber V
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj := by
  let L := smallEtaleInverseImageAbelian.{u, w} f
  let Φ := coefficientPointSmallEtale.{u, w} s
  let Ψ := coefficientPointSmallEtale.{u, w} (s ≫ f)
  let e := smallEtaleInverseImageStalkIso.{u, w} f s
  let a := smallEtaleInverseImageAbelianAdj.{u, w} f
  let b := Φ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let c := Ψ.skyscraperSheafAdjunction (A := AddCommGrpCat.{max u w})
  let q := smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
    f s AddCommGrpCat.{max u w}
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    (smallEtaleInverseImageStalkAdj.{u, w} f s) c F
  change ((a.comp b).ofNatIsoRight q).homEquiv F (Ψ.sheafFiber.obj F)
    (e.hom.app F) = c.unit.app F at h
  have htransport := Adjunction.homEquiv_ofNatIsoRight_apply (a.comp b) q
    (X := F) (Y := Ψ.sheafFiber.obj F) (e.hom.app F)
  have hcomp := congrFun
    (congrArg Equiv.toFun
      (congrFun (congrFun (Adjunction.comp_homEquiv a b) F) (Ψ.sheafFiber.obj F)))
    (e.hom.app F)
  have hh : a.homEquiv F _ (b.homEquiv (L.obj F) _ (e.hom.app F)) ≫
      q.hom.app (Ψ.sheafFiber.obj F) = c.unit.app F := by
    calc
      _ = (a.comp b).homEquiv F (Ψ.sheafFiber.obj F) (e.hom.app F) ≫
          q.hom.app (Ψ.sheafFiber.obj F) :=
        congrArg (fun k ↦ k ≫ q.hom.app (Ψ.sheafFiber.obj F)) hcomp.symm
      _ = ((a.comp b).ofNatIsoRight q).homEquiv F (Ψ.sheafFiber.obj F)
          (e.hom.app F) := htransport.symm
      _ = _ := h
  change (a.unit.app F ≫ (smallEtaleDirectImageAbelian.{u, w} f).map
    (b.homEquiv (L.obj F) _ (e.hom.app F))) ≫
      q.hom.app (Ψ.sheafFiber.obj F) = c.unit.app F at hh
  let V' := (smallEtaleBaseChange f).obj V
  let M := Ψ.sheafFiber.obj F
  let unitSection : F.obj.obj (op V) ⟶ (L.obj F).obj.obj (op V') :=
    (a.unit.app F).hom.app (op V)
  let t : (L.obj F).obj.obj (op V') ⟶ (Φ.skyscraperPresheaf M).obj (op V') :=
    (b.homEquiv (L.obj F) M (e.hom.app F)).hom.app (op V')
  let r : (Φ.skyscraperPresheaf M).obj (op V') ⟶
      (Ψ.skyscraperPresheaf M).obj (op V) := (q.hom.app M).hom.app (op V)
  let p : (Φ.skyscraperPresheaf M).obj (op V') ⟶ M := Pi.π _ x
  let π : (Ψ.skyscraperPresheaf M).obj (op V) ⟶ M :=
    Pi.π _ ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  let unitTarget : F.obj.obj (op V) ⟶ (Ψ.skyscraperPresheaf M).obj (op V) :=
    (c.unit.app F).hom.app (op V)
  have hp : ((unitSection ≫ t) ≫ r) ≫ π = unitTarget ≫ π :=
    congrArg (fun k : F ⟶ Ψ.skyscraperSheaf M ↦ k.hom.app (op V) ≫ π) hh
  have hr : r ≫ π = p :=
    smallEtaleSkyscraperDirectImageIso_hom_app_π.{u, (max u w) + 1, max u w, w}
      f s AddCommGrpCat.{max u w} M V x
  have ht : t ≫ p = Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F :=
    Φ.skyscraperSheafAdjunction_homEquiv_app_π (e.hom.app F) V' x
  have hv : unitTarget ≫ π = Ψ.toPresheafFiber V
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj :=
    Ψ.skyscraperSheafAdjunction_unit_app_π F V
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  have h₁ : unitSection ≫ (Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F) =
      unitSection ≫ (t ≫ p) :=
    congrArg (fun z ↦ unitSection ≫ z) ht.symm
  have h₂ : unitSection ≫ (t ≫ p) = unitSection ≫ (t ≫ (r ≫ π)) :=
    congrArg (fun z ↦ unitSection ≫ (t ≫ z)) hr.symm
  have h₃ : unitSection ≫ (t ≫ (r ≫ π)) = ((unitSection ≫ t) ≫ r) ≫ π :=
    (Category.assoc unitSection t (r ≫ π)).symm.trans
      (Category.assoc (unitSection ≫ t) r π).symm
  change unitSection ≫ (Φ.toPresheafFiber V' x (L.obj F).obj ≫ e.hom.app F) =
    Ψ.toPresheafFiber V ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) F.obj
  exact h₁.trans (h₂.trans (h₃.trans (hp.trans hv)))

end DerivedSections

end AlgebraicGeometry.Scheme

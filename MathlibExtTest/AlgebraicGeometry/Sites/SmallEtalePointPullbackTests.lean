/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageExact
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGeometricPointsCommonUniverse
public import Mathlib.Tactic.NormNum

/-!
# Integral section representatives through inverse image and geometric stalks

The section and its multiplication by three are formed in the original
skyscraper sheaf before the inverse-image unit is applied. The output reader
uses the inverse-image adjunction, the geometric reindexing of skyscrapers,
and the stalk counit. It is defined independently of the stalk
comparison. Multiplication by two gives two naturality routes with
value six. Scheme and coefficient universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DerivedSections

universe u w

namespace MathlibExtTest.SmallEtalePointPullback

variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (f : X ⟶ Y) (s : Spec (.of Ω) ⟶ X)

private abbrev M := AddCommGrpCat.of (ULift.{max u w} ℤ)
private abbrev L := smallEtaleInverseImageAbelian.{u, w} f
private abbrev Φ := smallEtaleGeometricPointCommon.{u, w} s
private abbrev Ψ := smallEtaleGeometricPointCommon.{u, w} (s ≫ f)
private abbrev F := (Ψ.{u, w} f s).skyscraperSheaf M.{u, w}
private def three : M.{u, w} ⟶ M.{u, w} := (3 : ℤ) • 𝟙 M.{u, w}
private def two : M.{u, w} ⟶ M.{u, w} := (2 : ℤ) • 𝟙 M.{u, w}

private def rawOne (V : Y.Etale) : M.{u, w} ⟶ (F.{u, w} f s).obj.obj (op V) :=
  Pi.lift (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ 𝟙 M.{u, w})

private def rawThree (V : Y.Etale) : M.{u, w} ⟶ (F.{u, w} f s).obj.obj (op V) :=
  rawOne.{u, w} f s V ≫ ((Ψ.{u, w} f s).skyscraperSheafFunctor.map three.{u, w}).hom.app (op V)

private def sourceReader : (Ψ.{u, w} f s).sheafFiber.obj (F.{u, w} f s) ⟶ M.{u, w} :=
  (Ψ.{u, w} f s).skyscraperSheafAdjunction.counit.app M.{u, w}

private def independentReader : (Φ.{u, w} s).sheafFiber.obj ((L.{u, w} f).obj (F.{u, w} f s)) ⟶ M.{u, w} :=
  (Φ.{u, w} s).sheafFiber.map (smallEtaleSkyscraperInverseImageMap.{u, w} f s M.{u, w}) ≫
    (Φ.{u, w} s).skyscraperSheafAdjunction.counit.app M.{u, w}

private def rawSourceClass (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    M.{u, w} ⟶ (Ψ.{u, w} f s).sheafFiber.obj (F.{u, w} f s) :=
  rawThree.{u, w} f s V ≫ (Ψ.{u, w} f s).toPresheafFiber V
    ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) (F.{u, w} f s).obj

private def rawUnitClass (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    M.{u, w} ⟶ (Φ.{u, w} s).sheafFiber.obj ((L.{u, w} f).obj (F.{u, w} f s)) :=
  rawThree.{u, w} f s V ≫ ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
    (F.{u, w} f s)).hom.app (op V) ≫ (Φ.{u, w} s).toPresheafFiber
      ((smallEtaleBaseChange f).obj V) x ((L.{u, w} f).obj (F.{u, w} f s)).obj

private theorem raw_three_projection (V : Y.Etale) (x : (Ψ.{u, w} f s).fiber.obj V) :
    rawThree.{u, w} f s V ≫ Pi.π (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ M.{u, w}) x = three.{u, w} := by
  change Pi.lift (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ 𝟙 M.{u, w}) ≫
    CategoryTheory.Limits.Pi.map (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ three.{u, w}) ≫ Pi.π _ x = three.{u, w}
  rw [CategoryTheory.Limits.Pi.map_π, ← Category.assoc,
    CategoryTheory.Limits.Pi.lift_comp_π, Category.id_comp]

private theorem source_class_reader (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawSourceClass.{u, w} f s V x ≫ sourceReader.{u, w} f s = three.{u, w} := by
  dsimp only [rawSourceClass, sourceReader]
  let t := (Ψ.{u, w} f s).toPresheafFiber V
    ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) (F.{u, w} f s).obj
  let c := (Ψ.{u, w} f s).skyscraperSheafAdjunction.counit.app M.{u, w}
  have h : t ≫ c = Pi.π (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ M.{u, w})
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) :=
    (Ψ.{u, w} f s).toPresheafFiber_skyscraperSheafAdjunction_counit
      M.{u, w} V ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x)
  exact (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w})
    (rawThree.{u, w} f s V) t c).trans
      ((congrArg (fun k => rawThree.{u, w} f s V ≫ k) h).trans
        (raw_three_projection.{u, w} f s V _))

private theorem unit_cocone_reader (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app (F.{u, w} f s)).hom.app (op V) ≫
        (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
          ((L.{u, w} f).obj (F.{u, w} f s)).obj ≫ independentReader.{u, w} f s =
      Pi.π (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ M.{u, w})
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) := by
  let q := smallEtaleSkyscraperInverseImageMap.{u, w} f s M.{u, w}
  have hu : ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
        (F.{u, w} f s)).hom.app (op V) ≫ q.hom.app (op ((smallEtaleBaseChange f).obj V)) =
      ((smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w} f s AddCommGrpCat.{max u w}).inv.app
        M.{u, w}).hom.app (op V) := by
    have h := congrArg
      (fun a : F.{u, w} f s ⟶ (smallEtaleDirectImageAbelian.{u, w} f).obj
          ((Φ.{u, w} s).skyscraperSheaf M.{u, w}) ↦ a.hom.app (op V))
      (smallEtaleSkyscraperInverseImageMap_unit_fac.{u, w} f s M.{u, w})
    exact h
  have hr : (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
      ((L.{u, w} f).obj (F.{u, w} f s)).obj ≫ independentReader.{u, w} f s =
        q.hom.app (op ((smallEtaleBaseChange f).obj V)) ≫
          Pi.π (fun (_ : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) ↦ M.{u, w}) x := by
    let t := (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
      ((L.{u, w} f).obj (F.{u, w} f s)).obj
    let m := (Φ.{u, w} s).presheafFiber.map q.hom
    let c := (Φ.{u, w} s).skyscraperSheafAdjunction.counit.app M.{u, w}
    let qV := q.hom.app (op ((smallEtaleBaseChange f).obj V))
    let t' := (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
      ((Φ.{u, w} s).skyscraperSheaf M.{u, w}).obj
    have hn : t ≫ m = qV ≫ t' :=
      (Φ.{u, w} s).toPresheafFiber_naturality q.hom ((smallEtaleBaseChange f).obj V) x
    have hc : t' ≫ c =
        Pi.π (fun (_ : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) ↦
          M.{u, w}) x :=
      (Φ.{u, w} s).toPresheafFiber_skyscraperSheafAdjunction_counit
        M.{u, w} ((smallEtaleBaseChange f).obj V) x
    change t ≫ (m ≫ c) = _
    exact (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) t m c).symm.trans
      ((congrArg (fun k => k ≫ c) hn).trans
        ((CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) qV t' c).trans
          (congrArg (fun k => qV ≫ k) hc)))
  let uV := ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
    (F.{u, w} f s)).hom.app (op V)
  let pV := Pi.π (fun (_ : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) ↦
    M.{u, w}) x
  have h₁ : uV ≫ (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
      ((L.{u, w} f).obj (F.{u, w} f s)).obj ≫ independentReader.{u, w} f s =
      (uV ≫ q.hom.app (op ((smallEtaleBaseChange f).obj V))) ≫ pV := by
    exact (congrArg (fun k => uV ≫ k) hr).trans
      (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) uV
        (q.hom.app (op ((smallEtaleBaseChange f).obj V))) pV).symm
  have h₂ : (uV ≫ q.hom.app (op ((smallEtaleBaseChange f).obj V))) ≫ pV =
      ((smallEtaleSkyscraperDirectImageIso.{u, (max u w) + 1, max u w, w}
        f s AddCommGrpCat.{max u w}).inv.app M.{u, w}).hom.app (op V) ≫ pV :=
    congrArg (fun k => k ≫ pV) hu
  have h₃ := smallEtaleSkyscraperDirectImageIso_inv_app_π.{u, (max u w) + 1, max u w, w}
    f s AddCommGrpCat.{max u w} M.{u, w} V x
  exact h₁.trans (h₂.trans h₃)

private theorem unit_class_reader (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawUnitClass.{u, w} f s V x ≫ independentReader.{u, w} f s = three.{u, w} := by
  let a := ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
    (F.{u, w} f s)).hom.app (op V)
  let t := (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
    ((L.{u, w} f).obj (F.{u, w} f s)).obj
  let c := independentReader.{u, w} f s
  have h : a ≫ t ≫ c =
      Pi.π (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ M.{u, w})
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) :=
    unit_cocone_reader.{u, w} f s V x
  exact (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w})
    (rawThree.{u, w} f s V) (a ≫ t) c).trans
      ((congrArg (fun k => rawThree.{u, w} f s V ≫ k)
        (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) a t c)).trans
          ((congrArg (fun k => rawThree.{u, w} f s V ≫ k) h).trans
            (raw_three_projection.{u, w} f s V _)))

private theorem actual_stalk_unit (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawUnitClass.{u, w} f s V x ≫ (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app
        (F.{u, w} f s) = rawSourceClass.{u, w} f s V x := by
  let a := ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
    (F.{u, w} f s)).hom.app (op V)
  let t := (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
    ((L.{u, w} f).obj (F.{u, w} f s)).obj
  let e := (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app (F.{u, w} f s)
  have h : a ≫ t ≫ e = (Ψ.{u, w} f s).toPresheafFiber V
      ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) (F.{u, w} f s).obj :=
    smallEtaleInverseImageStalkIso_toPresheafFiber.{u, w} f s (F.{u, w} f s) V x
  exact (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w})
    (rawThree.{u, w} f s V) (a ≫ t) e).trans
      ((congrArg (fun k => rawThree.{u, w} f s V ≫ k)
        (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) a t e)).trans
          (congrArg (fun k => rawThree.{u, w} f s V ≫ k) h))

private def sourceTwoRoute (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :=
  two.{u, w} ≫ rawUnitClass.{u, w} f s V x

private def targetTwoRoute (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :=
  rawUnitClass.{u, w} f s V x ≫ (Φ.{u, w} s).sheafFiber.map
    ((L.{u, w} f).map ((2 : ℤ) • 𝟙 (F.{u, w} f s)))

private theorem actual_naturality (V : Y.Etale)
    (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    sourceTwoRoute.{u, w} f s V x = targetTwoRoute.{u, w} f s V x := by
  let σ : F.{u, w} f s ⟶ F.{u, w} f s := (2 : ℤ) • 𝟙 (F.{u, w} f s)
  let a := ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app (F.{u, w} f s)).hom.app (op V)
  let t := (Φ.{u, w} s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
    ((L.{u, w} f).obj (F.{u, w} f s)).obj
  have hu : a ≫ ((L.{u, w} f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V)) =
      σ.hom.app (op V) ≫ a := by
    have h := congrArg (fun k : F.{u, w} f s ⟶
        (smallEtaleDirectImageAbelian.{u, w} f).obj ((L.{u, w} f).obj (F.{u, w} f s)) ↦
          k.hom.app (op V)) ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.naturality σ)
    exact h.symm
  have hraw : rawThree.{u, w} f s V ≫ σ.hom.app (op V) = two.{u, w} ≫ rawThree.{u, w} f s V := by
    change rawThree.{u, w} f s V ≫ ((2 : ℤ) • 𝟙 _) = ((2 : ℤ) • 𝟙 M.{u, w}) ≫ rawThree.{u, w} f s V
    rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp,
      Category.id_comp]
  have h₁ : targetTwoRoute.{u, w} f s V x = rawThree.{u, w} f s V ≫ a ≫
      ((L.{u, w} f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V)) ≫ t := by
    let m := (Φ.{u, w} s).presheafFiber.map (((L.{u, w} f).map σ).hom)
    have hn : t ≫ m =
        ((L.{u, w} f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V)) ≫ t :=
      (Φ.{u, w} s).toPresheafFiber_naturality
        (((L.{u, w} f).map σ).hom) ((smallEtaleBaseChange f).obj V) x
    exact (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w})
      (rawThree.{u, w} f s V) (a ≫ t) m).trans
        ((congrArg (fun k => rawThree.{u, w} f s V ≫ k)
          (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) a t m)).trans
            (congrArg (fun k => rawThree.{u, w} f s V ≫ a ≫ k) hn))
  have h₂ : rawThree.{u, w} f s V ≫ a ≫
      ((L.{u, w} f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V)) ≫ t =
      rawThree.{u, w} f s V ≫ σ.hom.app (op V) ≫ a ≫ t := by
    exact (congrArg (fun k => rawThree.{u, w} f s V ≫ k)
      (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w}) a
        (((L.{u, w} f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V))) t)).symm.trans
          ((congrArg (fun k => rawThree.{u, w} f s V ≫ k ≫ t) hu).trans
            (congrArg (fun k => rawThree.{u, w} f s V ≫ k)
              (CategoryTheory.Category.assoc (obj := AddCommGrpCat.{max u w})
                (σ.hom.app (op V)) a t)))
  have h₃ : rawThree.{u, w} f s V ≫ σ.hom.app (op V) ≫ a ≫ t =
      two.{u, w} ≫ rawThree.{u, w} f s V ≫ a ≫ t := by
    simpa only [Category.assoc] using congrArg (fun k => k ≫ a ≫ t) hraw
  have h₄ : two.{u, w} ≫ rawThree.{u, w} f s V ≫ a ≫ t =
      sourceTwoRoute.{u, w} f s V x := rfl
  exact (h₁.trans (h₂.trans (h₃.trans h₄))).symm

private def read (q : M.{u, w} ⟶ M.{u, w}) : ℤ := (q.hom (ULift.up (1 : ℤ))).down

private theorem three_value : read.{u, w} three.{u, w} = 3 := by
  change (3 : ℤ) • (1 : ℤ) = 3
  norm_num

private theorem two_three_value : read.{u, w} (two.{u, w} ≫ three.{u, w}) = 6 := by
  change (3 : ℤ) • ((2 : ℤ) • (1 : ℤ)) = 6
  norm_num

example : three.{u, w} ≠ 𝟙 M.{u, w} := by
  intro h
  have hv := congrArg read.{u, w} h
  change (3 : ℤ) • (1 : ℤ) = (1 : ℤ) at hv
  norm_num at hv

example (V : Y.Etale) (x : (Ψ.{u, w} f s).fiber.obj V) :
    rawOne.{u, w} f s V ≫ Pi.π (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ M.{u, w}) x = 𝟙 M.{u, w} :=
  CategoryTheory.Limits.Pi.lift_comp_π
    (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ 𝟙 M.{u, w}) x

example (V : Y.Etale) (x : (Ψ.{u, w} f s).fiber.obj V) :
    read.{u, w} (rawThree.{u, w} f s V ≫ Pi.π (fun (_ : (Ψ.{u, w} f s).fiber.obj V) ↦ M.{u, w}) x) = 3 := by
  rw [raw_three_projection.{u, w}]
  exact three_value.{u, w}

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read.{u, w} (rawSourceClass.{u, w} f s V x ≫ sourceReader.{u, w} f s) = 3 := by
  rw [source_class_reader.{u, w}]
  exact three_value.{u, w}

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read.{u, w} (rawUnitClass.{u, w} f s V x ≫ independentReader.{u, w} f s) = 3 := by
  rw [unit_class_reader.{u, w}]
  exact three_value.{u, w}

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawUnitClass.{u, w} f s V x ≫ (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app
        (F.{u, w} f s) = rawSourceClass.{u, w} f s V x := actual_stalk_unit.{u, w} f s V x

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read.{u, w} (rawUnitClass.{u, w} f s V x ≫ (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app
      (F.{u, w} f s) ≫ sourceReader.{u, w} f s) = 3 := by
  rw [← Category.assoc, actual_stalk_unit.{u, w}, source_class_reader.{u, w}]
  exact three_value.{u, w}

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read.{u, w} (sourceTwoRoute.{u, w} f s V x ≫ independentReader.{u, w} f s) = 6 := by
  dsimp only [sourceTwoRoute]
  rw [Category.assoc, unit_class_reader.{u, w}]
  exact two_three_value.{u, w}

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read.{u, w} (targetTwoRoute.{u, w} f s V x ≫ independentReader.{u, w} f s) = 6 := by
  rw [← actual_naturality.{u, w}]
  dsimp only [sourceTwoRoute]
  rw [Category.assoc, unit_class_reader.{u, w}]
  exact two_three_value.{u, w}

example (V : Y.Etale) (x : (Φ.{u, w} s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    sourceTwoRoute.{u, w} f s V x = targetTwoRoute.{u, w} f s V x := actual_naturality.{u, w} f s V x

example : PreservesFiniteLimits (smallEtaleInverseImageAbelian.{u, w} f) := inferInstance

example : PreservesFiniteColimits (smallEtaleInverseImageAbelian.{u, w} f) := inferInstance

end MathlibExtTest.SmallEtalePointPullback

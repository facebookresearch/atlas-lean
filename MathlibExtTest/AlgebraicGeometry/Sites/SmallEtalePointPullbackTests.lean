/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageExact
public import Mathlib.Tactic.NormNum

/-!
# Integral section representatives through inverse image and geometric stalks

The section and its multiplication by three are formed in the original
skyscraper sheaf before the inverse-image unit is applied. The output reader
uses the inverse-image adjunction, the geometric reindexing of skyscrapers,
and the native stalk counit. It is defined independently of the stalk
comparison. Multiplication by two gives two actual naturality routes with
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
private abbrev Φ := coefficientPointSmallEtale.{u, w} s
private abbrev Ψ := coefficientPointSmallEtale.{u, w} (s ≫ f)
private abbrev F := (Ψ f s).skyscraperSheaf M
private def three : M ⟶ M := (3 : ℤ) • 𝟙 M
private def two : M ⟶ M := (2 : ℤ) • 𝟙 M

private def rawOne (V : Y.Etale) : M ⟶ (F f s).obj.obj (op V) :=
  Pi.lift (fun (_ : (Ψ f s).fiber.obj V) ↦ 𝟙 M)

private def rawThree (V : Y.Etale) : M ⟶ (F f s).obj.obj (op V) :=
  rawOne f s V ≫ ((Ψ f s).skyscraperSheafFunctor.map three).hom.app (op V)

private def sourceReader : (Ψ f s).sheafFiber.obj (F f s) ⟶ M :=
  (Ψ f s).skyscraperSheafAdjunction.counit.app M

private def independentReader : (Φ s).sheafFiber.obj ((L f).obj (F f s)) ⟶ M :=
  (Φ s).sheafFiber.map (smallEtaleSkyscraperInverseImageMap.{u, w} f s M) ≫
    (Φ s).skyscraperSheafAdjunction.counit.app M

private def rawSourceClass (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    M ⟶ (Ψ f s).sheafFiber.obj (F f s) :=
  rawThree f s V ≫ (Ψ f s).toPresheafFiber V
    ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) (F f s).obj

private def rawUnitClass (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    M ⟶ (Φ s).sheafFiber.obj ((L f).obj (F f s)) :=
  rawThree f s V ≫ ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
    (F f s)).hom.app (op V) ≫ (Φ s).toPresheafFiber
      ((smallEtaleBaseChange f).obj V) x ((L f).obj (F f s)).obj

private theorem raw_three_projection (V : Y.Etale) (x : (Ψ f s).fiber.obj V) :
    rawThree f s V ≫ Pi.π (fun (_ : (Ψ f s).fiber.obj V) ↦ M) x = three := by
  change Pi.lift (fun (_ : (Ψ f s).fiber.obj V) ↦ 𝟙 M) ≫
    Pi.map (fun (_ : (Ψ f s).fiber.obj V) ↦ three) ≫ Pi.π _ x = three
  rw [Pi.map_π, ← Category.assoc, Pi.lift_π, Category.id_comp]

private theorem source_class_reader (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawSourceClass f s V x ≫ sourceReader f s = three := by
  dsimp only [rawSourceClass, sourceReader]
  rw [Category.assoc, (Ψ f s).toPresheafFiber_skyscraperSheafAdjunction_counit]
  exact raw_three_projection f s V _

private theorem unit_cocone_reader (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app (F f s)).hom.app (op V) ≫
        (Φ s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
          ((L f).obj (F f s)).obj ≫ independentReader f s =
      Pi.π (fun (_ : (Ψ f s).fiber.obj V) ↦ M)
        ((smallEtaleCoefficientFiberIso.{u, w} f s).hom.app V x) := by
  let q := smallEtaleSkyscraperInverseImageMap.{u, w} f s M
  have hu : ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app
        (F f s)).hom.app (op V) ≫ q.hom.app (op ((smallEtaleBaseChange f).obj V)) =
      ((smallEtaleSkyscraperDirectImageIso.{u, w} f s AddCommGrpCat.{max u w}).inv.app
        M).hom.app (op V) := by
    have h := congrArg
      (fun a : F f s ⟶ (smallEtaleDirectImageAbelian.{u, w} f).obj
          ((Φ s).skyscraperSheaf M) ↦ a.hom.app (op V))
      (smallEtaleSkyscraperInverseImageMap_unit_fac.{u, w} f s M)
    exact h
  have hr : (Φ s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
      ((L f).obj (F f s)).obj ≫ independentReader f s =
        q.hom.app (op ((smallEtaleBaseChange f).obj V)) ≫
          Pi.π (fun (_ : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) ↦ M) x := by
    dsimp only [independentReader]
    rw [← Category.assoc]
    change ((Φ s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
      ((L f).obj (F f s)).obj ≫ (Φ s).presheafFiber.map q.hom) ≫
        (Φ s).skyscraperSheafAdjunction.counit.app M = _
    rw [(Φ s).toPresheafFiber_naturality q.hom, Category.assoc,
      (Φ s).toPresheafFiber_skyscraperSheafAdjunction_counit]
  rw [hr, ← Category.assoc, hu, smallEtaleSkyscraperDirectImageIso_inv_app_π]

private theorem unit_class_reader (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawUnitClass f s V x ≫ independentReader f s = three := by
  dsimp only [rawUnitClass]
  simp only [Category.assoc]
  rw [unit_cocone_reader]
  exact raw_three_projection f s V _

private theorem actual_stalk_unit (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawUnitClass f s V x ≫ (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app
        (F f s) = rawSourceClass f s V x := by
  dsimp only [rawUnitClass, rawSourceClass]
  simp only [Category.assoc]
  rw [smallEtaleInverseImageStalkIso_toPresheafFiber]

private def sourceTwoRoute (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :=
  two ≫ rawUnitClass f s V x

private def targetTwoRoute (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :=
  rawUnitClass f s V x ≫ (Φ s).sheafFiber.map
    ((L f).map ((2 : ℤ) • 𝟙 (F f s)))

private theorem actual_naturality (V : Y.Etale)
    (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    sourceTwoRoute f s V x = targetTwoRoute f s V x := by
  let σ : F f s ⟶ F f s := (2 : ℤ) • 𝟙 (F f s)
  let a := ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.app (F f s)).hom.app (op V)
  let t := (Φ s).toPresheafFiber ((smallEtaleBaseChange f).obj V) x
    ((L f).obj (F f s)).obj
  have hu : a ≫ ((L f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V)) =
      σ.hom.app (op V) ≫ a := by
    have h := congrArg (fun k : F f s ⟶
        (smallEtaleDirectImageAbelian.{u, w} f).obj ((L f).obj (F f s)) ↦
          k.hom.app (op V)) ((smallEtaleInverseImageAbelianAdj.{u, w} f).unit.naturality σ)
    exact h.symm
  have hraw : rawThree f s V ≫ σ.hom.app (op V) = two ≫ rawThree f s V := by
    change rawThree f s V ≫ ((2 : ℤ) • 𝟙 _) = ((2 : ℤ) • 𝟙 M) ≫ rawThree f s V
    rw [Preadditive.comp_zsmul, Category.comp_id, Preadditive.zsmul_comp,
      Category.id_comp]
  apply Eq.symm
  calc
    targetTwoRoute f s V x = rawThree f s V ≫ a ≫
        ((L f).map σ).hom.app (op ((smallEtaleBaseChange f).obj V)) ≫ t := by
      dsimp only [targetTwoRoute, rawUnitClass]
      simp only [Category.assoc]
      change rawThree f s V ≫ a ≫ t ≫ (Φ s).presheafFiber.map
        (((L f).map σ).hom) = _
      rw [(Φ s).toPresheafFiber_naturality, Category.assoc]
    _ = rawThree f s V ≫ σ.hom.app (op V) ≫ a ≫ t := by
      simpa only [Category.assoc] using congrArg (fun k ↦ rawThree f s V ≫ k ≫ t) hu
    _ = two ≫ rawThree f s V ≫ a ≫ t := by
      simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ a ≫ t) hraw
    _ = sourceTwoRoute f s V x := rfl

private def read (q : M ⟶ M) : ℤ := (q.hom (ULift.up (1 : ℤ))).down

private theorem three_value : read three = 3 := by
  change (3 : ℤ) • (1 : ℤ) = 3
  norm_num

private theorem two_three_value : read (two ≫ three) = 6 := by
  change (3 : ℤ) • ((2 : ℤ) • (1 : ℤ)) = 6
  norm_num

example : three ≠ 𝟙 M := by
  intro h
  have hv := congrArg read h
  change (3 : ℤ) • (1 : ℤ) = (1 : ℤ) at hv
  norm_num at hv

example (V : Y.Etale) (x : (Ψ f s).fiber.obj V) :
    rawOne f s V ≫ Pi.π (fun (_ : (Ψ f s).fiber.obj V) ↦ M) x = 𝟙 M :=
  Pi.lift_π _ _

example (V : Y.Etale) (x : (Ψ f s).fiber.obj V) :
    read (rawThree f s V ≫ Pi.π (fun (_ : (Ψ f s).fiber.obj V) ↦ M) x) = 3 := by
  rw [raw_three_projection]
  exact three_value

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read (rawSourceClass f s V x ≫ sourceReader f s) = 3 := by
  rw [source_class_reader]
  exact three_value

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read (rawUnitClass f s V x ≫ independentReader f s) = 3 := by
  rw [unit_class_reader]
  exact three_value

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    rawUnitClass f s V x ≫ (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app
        (F f s) = rawSourceClass f s V x := actual_stalk_unit f s V x

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read (rawUnitClass f s V x ≫ (smallEtaleInverseImageStalkIso.{u, w} f s).hom.app
      (F f s) ≫ sourceReader f s) = 3 := by
  rw [← Category.assoc, actual_stalk_unit, source_class_reader]
  exact three_value

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read (sourceTwoRoute f s V x ≫ independentReader f s) = 6 := by
  dsimp only [sourceTwoRoute]
  rw [Category.assoc, unit_class_reader]
  exact two_three_value

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    read (targetTwoRoute f s V x ≫ independentReader f s) = 6 := by
  rw [← actual_naturality]
  dsimp only [sourceTwoRoute]
  rw [Category.assoc, unit_class_reader]
  exact two_three_value

example (V : Y.Etale) (x : (Φ s).fiber.obj ((smallEtaleBaseChange f).obj V)) :
    sourceTwoRoute f s V x = targetTwoRoute f s V x := actual_naturality f s V x

example : PreservesFiniteLimits (smallEtaleInverseImageAbelian.{u, w} f) := inferInstance

example : PreservesFiniteColimits (smallEtaleInverseImageAbelian.{u, w} f) := inferInstance

end MathlibExtTest.SmallEtalePointPullback

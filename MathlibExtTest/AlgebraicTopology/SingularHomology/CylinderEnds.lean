/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CylinderEnds
import MathlibExt.AlgebraicTopology.SingularHomology.HomologyCoproducts
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Data.ZMod.Basic

open AlgebraicTopology CylinderEnds CategoryTheory Limits unitInterval

noncomputable section

private abbrev H (G : AddCommGrpCat.{0}) (n : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj G
private abbrev RH (G : AddCommGrpCat.{0}) (n : ℕ) :=
  relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} G n

-- The ordinary integral relative homology of the annulus with both boundary circles is Z in
-- degree two. No point on a boundary circle has been collapsed to choose a basepoint.
example : Nonempty ((RH (AddCommGrpCat.of ℤ) 2).obj (cylinder.obj (TopCat.sphere 1)) ≅
    AddCommGrpCat.of ℤ) :=
  ⟨((suspensionIso (AddCommGrpCat.of ℤ) 1).app (TopCat.sphere 1)).symm ≪≫
    sphereHomologyDiagonalIso (AddCommGrpCat.of ℤ) 1 (by decide)⟩

private abbrev pt := TopCat.of Unit
private abbrev R := AddCommGrpCat.of (ZMod 4)
private abbrev P := cylinder.obj pt
private abbrev a : pt ⟶ P.snd := (TopCat.binaryCofan pt pt).inl
private abbrev b : pt ⟶ P.snd := (TopCat.binaryCofan pt pt).inr
private def across : TopCat.Homotopy (a ≫ P.map) (b ≫ P.map) where
  toFun := id
  continuous_toFun := continuous_id
  map_zero_left _ := rfl
  map_one_left _ := rfl

-- Independently read the first end by its H₀ augmentation and send the second end to zero.
-- The track of the interval and its reverse have respective readings 1 and 3, so they are
-- distinct nonzero relative classes even with torsion coefficients.
example : ∃ (u : (H R 0).obj pt) (read : (H R 0).obj P.snd ⟶ R),
    let eval := ((relativeSingularBoundary _ R 0).app P ≫ read).hom
    eval ((track R 0 pt a b across).hom u) = (1 : ZMod 4) ∧
      eval ((track R 0 pt b a across.symm).hom u) = (3 : ZMod 4) := by
  have : PathConnectedSpace pt := ⟨⟨()⟩, fun x y ↦ by cases x; cases y; exact Joined.refl _⟩
  let e := asIso (pt.singularHomology₀ε R)
  let l := (H R 0).map a
  let r := (H R 0).map b
  let c : IsColimit (BinaryCofan.mk l r) :=
    mapIsColimitOfPreservesOfIsColimit (H R 0) _ _ (TopCat.binaryCofanIsColimit pt pt)
  let read : (H R 0).obj P.snd ⟶ R := BinaryCofan.IsColimit.desc c e.hom 0
  have hl : l ≫ read = e.hom := BinaryCofan.IsColimit.inl_desc c _ _
  have hr : r ≫ read = 0 := BinaryCofan.IsColimit.inr_desc c _ _
  let z : (H R 0).obj pt ⟶ (RH R 1).obj P := track R 0 pt a b across
  let δ : (RH R 1).obj P ⟶ (H R 0).obj P.snd := (relativeSingularBoundary _ R 0).app P
  let eval := δ ≫ read
  have hb : z ≫ δ = l - r := track_boundary R 0 pt a b across
  have h : z ≫ eval = e.hom := by
    change z ≫ δ ≫ read = _
    rw [← Category.assoc, hb, Preadditive.sub_comp, hl, hr, sub_zero]
  have one_eq := ConcreteCategory.congr_hom (show e.inv ≫ z ≫ eval = 𝟙 R by rw [h, e.inv_hom_id])
    (1 : ZMod 4)
  refine ⟨e.inv.hom 1, read, one_eq, ?_⟩
  rw [track_symm]
  change eval.hom (-(z.hom (e.inv.hom (1 : ZMod 4)))) = 3
  rw [map_neg, show eval.hom (z.hom (e.inv.hom 1)) = 1 from one_eq]
  decide

private abbrev circleX := TopCat.sphere.{0} 1
private abbrev annulus (G : AddCommGrpCat.{0}) := (RH G 2).obj (cylinder.obj circleX)
private def circleCoord (G : AddCommGrpCat.{0}) : (H G 1).obj circleX ≅ G :=
  sphereHomologyDiagonalIso G 1 (by decide)
private def cylCoord (G : AddCommGrpCat.{0}) : (H G 1).obj circleX ≅ annulus G :=
  (suspensionIso G 1).app circleX
private def annulusMap {G K : AddCommGrpCat.{0}} (q : G ⟶ K) : annulus G ⟶ annulus K :=
  ((relativeSingularHomologyCoefficientFunctor (C := AddCommGrpCat.{0}) 2).map q).app _

private def coordinateMap {G K : AddCommGrpCat.{0}} (q : G ⟶ K) : G ⟶ K :=
  ((circleCoord G).inv ≫ (cylCoord G).hom) ≫ annulusMap q ≫
    ((cylCoord K).inv ≫ (circleCoord K).hom)

private lemma annulus_reduction {G K : AddCommGrpCat.{0}} (q : G ⟶ K) : coordinateMap q = q := by
  unfold coordinateMap
  let f : (H G 1).obj circleX ⟶ (H K 1).obj circleX :=
    ((singularHomologyFunctor AddCommGrpCat.{0} 1).map q).app circleX
  have hs : (cylCoord G).hom ≫ annulusMap q = f ≫ (cylCoord K).hom :=
    (suspension_naturality_coefficient G 1 circleX q).symm
  have hc : f ≫ (circleCoord K).hom = (circleCoord G).hom ≫ q :=
    sphereHomologyDiagonalIso_hom_naturality_coefficient q 1 (by decide)
  rw [Category.assoc, ← Category.assoc (cylCoord G).hom, hs, Category.assoc]
  simp only [Iso.hom_inv_id_assoc, hc, Iso.inv_hom_id_assoc]

-- Reducing the integral annulus class of coordinate seven modulo four gives coordinate three.
example : (coordinateMap (AddCommGrpCat.ofHom (Int.castAddHom (ZMod 4)))).hom 7 = 3 := by
  rw [annulus_reduction]
  change (7 : ZMod 4) = 3
  decide

-- A homotopy in the ambient space can witness a nonzero relative group even when no homotopy
-- within the subspace exists. This test uses only the two induced maps and the actual homotopy.
example {X : TopCat.{0}} {Q : TopPair.{0}} (G : AddCommGrpCat.{0}) (n : ℕ) (f g : X ⟶ Q.snd)
    (F : TopCat.Homotopy (f ≫ Q.map) (g ≫ Q.map)) (h : (H G n).map f ≠ (H G n).map g) :
    ¬IsZero ((RH G (n + 1)).obj Q) := by
  intro hz
  have z : track G n X f g F = 0 := hz.eq_of_tgt _ _
  have hd := track_boundary G n X f g F
  rw [z, zero_comp] at hd
  exact h (sub_eq_zero.mp hd.symm)

end

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

import MathlibExt.CategoryTheory.Comonad.BalancedCotensor
import Mathlib.CategoryTheory.Monad.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Tactic

/-!
# An integral balanced cotensor for the product comonad

The right coaction chooses the Boolean label `false`; the left coaction
remembers the label of `Bool × ℤ`. The two cobar cofaces disagree on
`(true, 1)`, while `(false, m)` lifts into their native equalizer. The
compatible coefficient map multiplies the integer coordinate by three.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Comonad

namespace MathlibExtTest.IntegralProductCotensor

private abbrev J := Discrete PUnit
private abbrev point : J := ⟨PUnit.unit⟩
private abbrev X := Bool × ℤ
private abbrev G : Comonad (Type) := prodComonad Bool
private abbrev Q : J ⥤ Type := (Functor.const J).obj ℤ
private abbrev L₀ : J ⥤ Type := (Functor.const J).obj X

private def rightCoaction : 𝟭 (Type) ⟶ G ⋙ 𝟭 (Type) where
  app Y := prod.lift (fun _ : Y => false) (𝟙 Y)
  naturality {Y Z} f := by
    change f ≫ prod.lift (fun _ : Z => false) (𝟙 Z) =
      prod.lift (fun _ : Y => false) (𝟙 Y) ≫ prod.map (𝟙 Bool) f
    apply prod.hom_ext
    · funext y
      simp [Category.assoc]
    · simp [Category.assoc]

private def R : RightComodule G (Type) :=
  RightComodule.mk (𝟭 (Type)) rightCoaction
    (fun Y => by
      change prod.lift (fun _ : Y => false) (𝟙 Y) ≫ prod.snd = 𝟙 Y
      simp)
    (fun Y => by
      change prod.lift (fun _ : Y => false) (𝟙 Y) ≫
          prod.lift (prod.fst : G.obj Y ⟶ Bool) (𝟙 (G.obj Y)) =
        prod.lift (fun _ : Y => false) (𝟙 Y) ≫
          prod.lift (fun _ : G.obj Y => false) (𝟙 (G.obj Y))
      apply prod.hom_ext
      · funext y
        simp [Category.assoc]
      · simp [Category.assoc])

private def leftCoaction : L₀ ⟶ L₀ ⋙ G.toFunctor where
  app _ := prod.lift (fun x : X => x.1) (𝟙 X)
  naturality _ _ f := by
    change 𝟙 X ≫ prod.lift (fun x : X => x.1) (𝟙 X) =
      prod.lift (fun x : X => x.1) (𝟙 X) ≫ G.map (𝟙 X)
    simp

private def L : LeftComodule J G :=
  LeftComodule.mk L₀ leftCoaction
    (fun _ => by
      change prod.lift (fun x : X => x.1) (𝟙 X) ≫ prod.snd = 𝟙 X
      simp)
    (fun _ => by
      change prod.lift (fun x : X => x.1) (𝟙 X) ≫
          prod.lift (prod.fst : G.obj X ⟶ Bool) (𝟙 (G.obj X)) =
        prod.lift (fun x : X => x.1) (𝟙 X) ≫
          prod.map (𝟙 Bool) (prod.lift (fun x : X => x.1) (𝟙 X))
      apply prod.hom_ext <;> simp [Category.assoc])

private def pairing : Q ⟶ cobarObj G R L 0 where
  app _ m := (false, m)
  naturality _ _ _ := rfl

private theorem pairing_condition :
    pairing ≫ cobalanceFst G R L = pairing ≫ cobalanceSnd G R L := by
  apply NatTrans.ext
  intro a
  change (fun m : ℤ => (false, m)) ≫
      prod.lift (fun _ : X => false) (𝟙 X) =
    (fun m : ℤ => (false, m)) ≫ prod.lift (fun x : X => x.1) (𝟙 X)
  apply prod.hom_ext
  · funext m
    simp [Category.assoc]
  · simp [Category.assoc]

private abbrev B : J ⥤ Type := balancedCotensor G R L
private def liftMap : Q ⟶ B :=
  balancedCotensorLift (G := G) (R := R) (L := L) pairing pairing_condition
private def element (m : ℤ) : B.obj point := liftMap.app point m
private def reader (x : B.obj point) : ℤ :=
  ((balancedCotensorι G R L).app point x).2

private theorem reader_element (m : ℤ) : reader (element m) = m := by
  have h := congrArg
    (fun f : Q ⟶ cobarObj G R L 0 => f.app point m)
    (balancedCotensorLift_ι (G := G) (R := R) (L := L) pairing pairing_condition)
  change (balancedCotensorι G R L).app point (element m) = (false, m) at h
  exact congrArg Prod.snd h

private def tripleQ : Q ⟶ Q where
  app _ m := 3 * m
  naturality _ _ _ := rfl

private def tripleLeft : L ⟶ L where
  f :=
    { app := fun _ x => (x.1, 3 * x.2)
      naturality := fun _ _ _ => rfl }
  h := by
    apply NatTrans.ext
    intro a
    change prod.lift (fun x : X => x.1) (𝟙 X) ≫
        prod.map (𝟙 Bool) (fun x : X => (x.1, 3 * x.2)) =
      (fun x : X => (x.1, 3 * x.2)) ≫ prod.lift (fun x : X => x.1) (𝟙 X)
    apply prod.hom_ext
    · funext x
      simp [Category.assoc]
    · simp [Category.assoc]

private def scaleMap : B ⟶ B := balancedCotensorMap (𝟙 R) tripleLeft

private theorem scale_lift : liftMap ≫ scaleMap = tripleQ ≫ liftMap := by
  apply balancedCotensor_hom_ext (G := G) (R := R) (L := L)
  calc
    (liftMap ≫ scaleMap) ≫ balancedCotensorι G R L =
        liftMap ≫ (scaleMap ≫ balancedCotensorι G R L) := Category.assoc _ _ _
    _ = liftMap ≫ (balancedCotensorι G R L ≫ cobarMap (𝟙 R) tripleLeft 0) := by
      rw [scaleMap, balancedCotensorMap_ι]
    _ = (liftMap ≫ balancedCotensorι G R L) ≫ cobarMap (𝟙 R) tripleLeft 0 :=
      (Category.assoc _ _ _).symm
    _ = pairing ≫ cobarMap (𝟙 R) tripleLeft 0 := by
      rw [liftMap, balancedCotensorLift_ι]
    _ = tripleQ ≫ pairing := by
      ext a m
      rfl
    _ = tripleQ ≫ (liftMap ≫ balancedCotensorι G R L) := by
      rw [liftMap, balancedCotensorLift_ι]
    _ = (tripleQ ≫ liftMap) ≫ balancedCotensorι G R L :=
      (Category.assoc _ _ _).symm

private theorem scale_element (m : ℤ) : scaleMap.app point (element m) = element (3 * m) := by
  have h := congrArg (fun f : Q ⟶ B => f.app point m) scale_lift
  exact h

/-- The two native cofaces disagree on a point with the other Boolean label. -/
example :
    (prod.fst : G.obj X ⟶ Bool) ((cobalanceFst G R L).app point (true, 1)) ≠
      (prod.fst : G.obj X ⟶ Bool) ((cobalanceSnd G R L).app point (true, 1)) := by
  have hf : (cobalanceFst G R L).app point ≫ (prod.fst : G.obj X ⟶ Bool) =
      (fun _ : X => false) := by
    change prod.lift (fun _ : X => false) (𝟙 X) ≫ prod.fst = _
    simp
  have hs : (cobalanceSnd G R L).app point ≫ (prod.fst : G.obj X ⟶ Bool) =
      (fun x : X => x.1) := by
    change prod.lift (fun x : X => x.1) (𝟙 X) ≫ prod.fst = _
    simp
  intro h
  exact (by decide : (false : Bool) ≠ true) ((congrFun hf (true, 1)).symm.trans
    (h.trans (congrFun hs (true, 1))))

/-- The native cotensor contains a generator with a nonzero integral value. -/
example : reader (element 1) ≠ 0 := by
  rw [reader_element]
  decide

/-- Its value at the first generator is three. -/
example : reader (scaleMap.app point (element 1)) = 3 := by
  rw [scale_element, reader_element]
  norm_num

/-- The induced cotensor map is not the identity on that generator. -/
example : scaleMap.app point (element 1) ≠ element 1 := by
  intro h
  have hr := congrArg reader h
  simp only [scale_element, reader_element] at hr
  norm_num at hr

end MathlibExtTest.IntegralProductCotensor

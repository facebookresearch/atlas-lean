/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTEdgeEnlargement
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents

/-!
Adding the path `8 → 12 → 24` joins the support of four. Its middle vertex is absent at eight,
so the two ends still carry independent residues there.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTEdgeEnlargementTests

open HigherTupleSparseCRTComponentsTests (point castMap point_cast rings casts two)
attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev J := Fin 3
private def m : J → ℕ := ![8, 12, 24]
private abbrev old (_ _ : J) : Prop := False
private abbrev added (i j : J) : Prop := i.val + 1 = j.val
private theorem hm : ∀ i, m i ≠ 0 := by decide
private abbrev D (a : ℕ) := higherInfinitesimalsTuple (ZMod a) 3 2
private abbrev g (i j : J) := Nat.gcd (m i) (m j)
private def good (i : J) : Fin 2 → ℕ := if i = 0 then ![2, 0] else ![6, 0]
private def bad (i : J) : Fin 2 → ℕ := if i = 0 then ![4, 0] else good i
private theorem goodWords : ∀ i (w : Fin 4 → Fin 2), m i ∣ ∏ j, good i (w j) := by decide
private theorem badWords : ∀ i (w : Fin 4 → Fin 2), m i ∣ ∏ j, bad i (w j) := by decide

private def survives : FiniteCRTSparseTupleFamily m added 3 2 PUnit :=
  ⟨fun i ↦ point (good i) (goodWords i), fun i j hij ↦ by
    change point (good i) (goodWords i) ≫ castMap (Nat.gcd_dvd_left (m i) (m j)) =
      point (good j) (goodWords j) ≫ castMap (Nat.gcd_dvd_right (m i) (m j))
    rw [point_cast, point_cast]
    apply hom_ext (ZMod (g i j)) 3 2
    intro c
    simp only [lift_coord]
    exact ConcreteCategory.ext_apply fun _ ↦
      (by decide : ∀ a b : J, added a b → ∀ l : Fin 2,
        (good a l : ZMod (g a b)) = (good b l : ZMod (g a b))) i j hij c⟩

private def forgotten : FiniteCRTSparseTupleFamily m old 3 2 PUnit :=
  ⟨survives.val, fun _ _ h ↦ h.elim⟩
private def fails : FiniteCRTSparseTupleFamily m old 3 2 PUnit :=
  ⟨fun i ↦ point (bad i) (badWords i), fun _ _ h ↦ h.elim⟩
private abbrev cmp (E : J → J → Prop) := crtSparseTupleComponentsEquiv m E rings casts 3 2 PUnit hm
private abbrev cls (E : J → J → Prop) (q : ℕ) (i : J) (h : q ∣ m i) :
    CRTSupportComponents m E q := Quot.mk _ ⟨i, h⟩

example : cls added 4 0 (by decide) = cls added 4 2 (by decide) := by
  have h₁ : cls added 4 0 (by decide) = cls added 4 1 (by decide) := Quot.sound (by decide)
  have h₂ : cls added 4 1 (by decide) = cls added 4 2 (by decide) := Quot.sound (by decide)
  exact h₁.trans h₂

example : cls added 8 0 (by decide) ≠ cls added 8 2 (by decide) := by
  let side : CRTSupportComponents m added 8 → Bool :=
    Quot.lift (fun i : {i : J // 8 ∣ m i} ↦ decide (i.val = 2)) (by
      intro i j e
      exact ((by decide : ∀ a b : J, 8 ∣ m a → 8 ∣ m b → ¬ added a b)
        i.val j.val i.property j.property e).elim)
  intro h
  exact (by decide : side (cls added 8 0 (by decide)) ≠ side (cls added 8 2 (by decide)))
    (congrArg side h)

private theorem readAt (E : J → J → Prop) (x : FiniteCRTSparseTupleFamily m E 3 2 PUnit)
    (p : {p : ℕ // p.Prime}) (e : ℕ) (i : J) (h : p.val ^ e ∣ m i)
    (a : Fin 2 → ℕ) (w : ∀ v : Fin 4 → Fin 2, m i ∣ ∏ j, a (v j))
    (hx : x.val i = point a w) :
    ((cmp E x).value p e (cls E _ i h) ≫ coord (ZMod (p.val ^ e)) 3 2 0) PUnit.unit =
      (a 0 : ZMod (p.val ^ e)) := by
  change ((x.val i ≫ castMap h) ≫ coord _ 3 2 0) PUnit.unit = _
  rw [hx, point_cast, lift_coord]
  rfl

example : ((cmp old forgotten).value two 2 (cls old 4 0 (by decide)) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    ((cmp added survives).value two 2 (cls added 4 2 (by decide)) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    ((cmp added survives).value two 3 (cls added 8 0 (by decide)) ≫
      coord (ZMod 8) 3 2 0) PUnit.unit = 2 ∧
    ((cmp added survives).value two 3 (cls added 8 2 (by decide)) ≫
      coord (ZMod 8) 3 2 0) PUnit.unit = 6 :=
  ⟨(readAt old forgotten two 2 0 (by decide) (good 0) (goodWords 0) rfl).trans
      (by decide),
    (readAt added survives two 2 2 (by decide) (good 2) (goodWords 2) rfl).trans
      (by decide),
    (readAt added survives two 3 0 (by decide) (good 0) (goodWords 0) rfl).trans
      (by decide),
    (readAt added survives two 3 2 (by decide) (good 2) (goodWords 2) rfl).trans
      (by decide)⟩

example : ((cmp old fails).value two 2 (cls old 4 0 (by decide)) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 0 ∧
    ((cmp old fails).value two 2 (cls old 4 1 (by decide)) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 :=
  ⟨(readAt old fails two 2 0 (by decide) (bad 0) (badWords 0) rfl).trans
      (by decide),
    (readAt old fails two 2 1 (by decide) (bad 1) (badWords 1) rfl).trans
      (by decide)⟩

example : ¬ ∃ x : FiniteCRTSparseTupleFamily m added 3 2 PUnit, x.val = fails.val := by
  rintro ⟨x, hx⟩
  have h := x.property 0 1 (by decide)
  change x.val 0 ≫ castMap (Nat.gcd_dvd_left (m 0) (m 1)) =
    x.val 1 ≫ castMap (Nat.gcd_dvd_right (m 0) (m 1)) at h
  rw [hx] at h
  change point (bad 0) (badWords 0) ≫ castMap (Nat.gcd_dvd_left (m 0) (m 1)) =
    point (bad 1) (badWords 1) ≫ castMap (Nat.gcd_dvd_right (m 0) (m 1)) at h
  rw [point_cast, point_cast] at h
  have eq := congrArg (fun f : PUnit ⟶ D (g 0 1) ↦
    (f ≫ coord (ZMod (g 0 1)) 3 2 0) PUnit.unit) h
  rw [lift_coord, lift_coord] at eq
  exact (by decide : (4 : ZMod (g 0 1)) ≠ 6) eq

example : (cmp old forgotten).value two 2 (cls old 4 0 (by decide)) =
    (cmp added survives).value two 2 (cls added 4 0 (by decide)) := by
  have h := crtSparseTupleComponentsEquiv_forgetEdges m (E := old) (F := added)
    (fun _ _ h ↦ h.elim) rings casts 3 2 PUnit hm survives
  exact congrArg (fun y : CRTSupportTupleData m old rings casts 3 2 PUnit ↦
    y.value two 2 (cls old 4 0 (by decide))) h

private abbrev enlargedData := cmp added survives
private theorem four_dvd_eight : 4 ∣ 8 := by decide

/-- Both distinct upper components reduce to the same lower component, at their own vertices. -/
example :
    enlargedData.value two 3 (cls added 8 0 (by decide)) ≫ castMap four_dvd_eight =
      enlargedData.value two 2 (cls added 4 0 (by decide)) ∧
    enlargedData.value two 3 (cls added 8 2 (by decide)) ≫ castMap four_dvd_eight =
      enlargedData.value two 2 (cls added 4 2 (by decide)) :=
  ⟨enlargedData.reduce two 2 3 (by decide) 0 (by decide),
    enlargedData.reduce two 2 3 (by decide) 2 (by decide)⟩

private theorem high_cast_read (i : J) (hi : 8 ∣ m i) :
    ((enlargedData.value two 3 (cls added 8 i hi) ≫ castMap four_dvd_eight) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = (good i 0 : ZMod 4) := by
  rw [Category.assoc, map_coord, ← Category.assoc]
  change ZMod.castHom four_dvd_eight (ZMod 4)
    ((enlargedData.value two 3 (cls added 8 i hi) ≫ coord (ZMod 8) 3 2 0) PUnit.unit) = _
  have read :
      ((enlargedData.value two 3 (cls added 8 i hi)) ≫ coord (ZMod 8) 3 2 0) PUnit.unit =
        (good i 0 : ZMod 8) :=
    readAt added survives two 3 i hi (good i) (goodWords i) rfl
  rw [read, map_natCast]

example :
    ((enlargedData.value two 3 (cls added 8 0 (by decide)) ≫ castMap four_dvd_eight) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    ((enlargedData.value two 3 (cls added 8 2 (by decide)) ≫ castMap four_dvd_eight) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    (enlargedData.value two 2 (cls added 4 0 (by decide)) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 ∧
    (enlargedData.value two 2 (cls added 4 2 (by decide)) ≫
      coord (ZMod 4) 3 2 0) PUnit.unit = 2 :=
  ⟨(high_cast_read 0 (by decide)).trans (by decide),
    (high_cast_read 2 (by decide)).trans (by decide),
    (readAt added survives two 2 0 (by decide) (good 0) (goodWords 0) rfl).trans (by decide),
    (readAt added survives two 2 2 (by decide) (good 2) (goodWords 2) rfl).trans (by decide)⟩

end HigherTupleSparseCRTEdgeEnlargementTests

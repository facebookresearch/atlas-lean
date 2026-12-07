/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTEdgeImage
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTEdgeEnlargement
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents

/-!
For the path through moduli `8`, `12`, and `24`, the residues at the two ends can differ at
exponent three, but not at exponent two or one. Membership in the image concerns the entire
family of nested choices, not only the top layer.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTEdgeImageTests

open HigherTupleSparseCRTComponentsTests (castMap point point_cast rings casts two)
open HigherTupleSparseCRTEdgeEnlargementTests
  (J m old added hm D g good bad goodWords badWords survives forgotten fails cmp cls readAt
    four_dvd_eight enlargedData)
attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private theorem incl : ∀ i j, old i j → added i j := fun _ _ e ↦ e.elim
private def image (y : CRTSupportTupleData m old rings casts 3 2 PUnit) : Prop :=
  ∃ x : FiniteCRTSparseTupleFamily m added 3 2 PUnit,
    cmp old ⟨x.val, fun i j e ↦ x.property i j (incl i j e)⟩ = y

private theorem good_in_image : image (cmp old forgotten) := ⟨survives, rfl⟩

example : ¬ image (cmp old fails) := by
  rintro ⟨x, h⟩
  have hx := congrArg (cmp old).symm h
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hx
  have hxv := congrArg Subtype.val hx
  have he := x.property 0 1 (by decide)
  change x.val 0 ≫ castMap (Nat.gcd_dvd_left (m 0) (m 1)) =
    x.val 1 ≫ castMap (Nat.gcd_dvd_right (m 0) (m 1)) at he
  change x.val = fails.val at hxv
  rw [hxv] at he
  change point (bad 0) (badWords 0) ≫ castMap (Nat.gcd_dvd_left (m 0) (m 1)) =
    point (bad 1) (badWords 1) ≫ castMap (Nat.gcd_dvd_right (m 0) (m 1)) at he
  rw [point_cast, point_cast] at he
  have read := congrArg (fun f : PUnit ⟶ D (g 0 1) ↦
    (f ≫ coord (ZMod (g 0 1)) 3 2 0) PUnit.unit) he
  rw [lift_coord, lift_coord] at read
  exact (by decide : (4 : ZMod (g 0 1)) ≠ 6) read

/-- Passing to the larger support does not lose the independent top choices. It preserves
both reductions down the full chain of smaller exponents at each original representative. -/
example (i : J) (h8 : 8 ∣ m i) :
    (enlargedData.value two 3 (cls added 8 i h8) ≫ castMap four_dvd_eight) ≫
        castMap (by decide : 2 ∣ 4) =
      enlargedData.value two 1 (cls added 2 i ((by decide : 2 ∣ 8).trans h8)) := by
  have h4 : 4 ∣ m i := four_dvd_eight.trans h8
  have h₁ : enlargedData.value two 3 (cls added 8 i h8) ≫ castMap four_dvd_eight =
      enlargedData.value two 2 (cls added 4 i h4) :=
    enlargedData.reduce two 2 3 (by decide) i h8
  have h₂ : enlargedData.value two 2 (cls added 4 i h4) ≫ castMap (by decide : 2 ∣ 4) =
      enlargedData.value two 1 (cls added 2 i ((by decide : 2 ∣ 8).trans h8)) :=
    enlargedData.reduce two 1 2 (by decide) i h4
  exact (congrArg (fun f : PUnit ⟶ D 4 ↦ f ≫ castMap (by decide : 2 ∣ 4)) h₁).trans h₂

private theorem read_cast {a b : ℕ} (h : b ∣ a) (f : PUnit ⟶ D a) :
    ((f ≫ castMap h) ≫ coord (ZMod b) 3 2 0) PUnit.unit =
      ZMod.castHom h (ZMod b) ((f ≫ coord (ZMod a) 3 2 0) PUnit.unit) := by
  rw [Category.assoc, map_coord, ← Category.assoc]
  rfl

private theorem chain_read (i : J) (h8 : 8 ∣ m i) :
    (((enlargedData.value two 3 (cls added 8 i h8) ≫ castMap four_dvd_eight) ≫
        castMap (by decide : 2 ∣ 4)) ≫ coord (ZMod 2) 3 2 0) PUnit.unit = (good i 0 : ZMod 2) := by
  rw [read_cast (by decide : 2 ∣ 4), read_cast four_dvd_eight]
  have h : (enlargedData.value two 3 (cls added 8 i h8) ≫ coord (ZMod 8) 3 2 0) PUnit.unit =
      (good i 0 : ZMod 8) := readAt added survives two 3 i h8 (good i) (goodWords i) rfl
  rw [h, map_natCast, map_natCast]

example :
    (((enlargedData.value two 3 (cls added 8 0 (by decide)) ≫ castMap four_dvd_eight) ≫
        castMap (by decide : 2 ∣ 4)) ≫ coord (ZMod 2) 3 2 0) PUnit.unit = 0 ∧
    (((enlargedData.value two 3 (cls added 8 2 (by decide)) ≫ castMap four_dvd_eight) ≫
        castMap (by decide : 2 ∣ 4)) ≫ coord (ZMod 2) 3 2 0) PUnit.unit = 0 ∧
    (enlargedData.value two 1 (cls added 2 0 (by decide)) ≫
      coord (ZMod 2) 3 2 0) PUnit.unit = 0 ∧
    (enlargedData.value two 1 (cls added 2 2 (by decide)) ≫
      coord (ZMod 2) 3 2 0) PUnit.unit = 0 :=
  ⟨(chain_read 0 (by decide)).trans (by decide), (chain_read 2 (by decide)).trans (by decide),
    (readAt added survives two 1 0 (by decide) (good 0) (goodWords 0) rfl).trans (by decide),
    (readAt added survives two 1 2 (by decide) (good 2) (goodWords 2) rfl).trans (by decide)⟩

private abbrev qmap (q : ℕ) : CRTSupportComponents m old q → CRTSupportComponents m added q :=
  Quot.lift (fun i : {i : J // q ∣ m i} ↦ Quot.mk _ i)
    (fun i j (e : old i.val j.val) ↦ Quot.sound (incl i.val j.val e))

example (a b : CRTSupportComponents m old 4) (hab : qmap 4 a = qmap 4 b) :
    (cmp old forgotten).value two 2 a = (cmp old forgotten).value two 2 b :=
  (crtSparseTupleComponents_forgetEdges_image_iff m incl rings casts 3 2 PUnit hm
    (cmp old forgotten)).mp good_in_image two 2 a b hab

end HigherTupleSparseCRTEdgeImageTests

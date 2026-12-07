/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTObstruction
import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRT

/-!
On the chain `24 — 40 — 6 — 56`, the support of four has two components.
The first two factors can carry the residue of `210`; the other two carry zero.
The edges have gcds `8`, `2`, and `2`, whereas the endpoints disagree modulo `8`.
-/

noncomputable section

open CategoryTheory Limits higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleSparseCRTObstructionTests

open HigherTupleSparseCRTTests (point point_read)
attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private abbrev J := Fin 4
private def m : J → ℕ := ![24, 40, 6, 56]
private abbrev edge (i j : J) : Prop := (i.val + 1 = j.val)
private abbrev step (i j : J) : Prop :=
  (edge i j ∨ edge j i) ∧ 2 ^ (1 + 1) ∣ m i ∧ 2 ^ (1 + 1) ∣ m j
private theorem reached (i : J) (h : Relation.ReflTransGen step 0 i) : i = 0 ∨ i = 1 := by
  have keep : ∀ i j, i = 0 ∨ i = 1 → step i j → j = 0 ∨ j = 1 := by decide
  induction h with
  | refl => exact Or.inl rfl
  | tail _ last ih => exact keep _ _ ih last

private def eval (i : J) : (PUnit ⟶ ZMod (m i)) →+* ZMod (m i) where
  toFun f := f PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

example : ∃ x : FiniteCRTSparseTupleFamily m edge 2 2 PUnit,
    ¬ ∃ y : FiniteCRTTupleFamily m 2 2 PUnit, y.val = x.val := by
  apply exists_sparseTuple_not_pairwise_of_separated_support m edge 2 2
    (by decide) eval (fun _ _ ↦ rfl) 0 (p := 2) (d := 1) Nat.prime_two 0 3 (by decide) (by decide)
  · intro h
    exact (by decide : ¬ ((3 : J) = 0 ∨ (3 : J) = 1)) (reached 3 h)
  · intro i h
    have bounded (j : J) (hn : ¬ (2 : ℕ) ^ 4 ∣ m j) : (m j).factorization 2 ≤ 3 := by
      have hm : ∀ l : J, m l ≠ 0 := by decide
      exact Nat.le_of_lt_succ (not_le.mp
        (mt (Nat.prime_two.pow_dvd_iff_le_factorization (hm j)).mpr hn))
    rcases reached i h with rfl | rfl <;> exact bounded _ (by decide)

private def a (i : J) (_ : Fin 2) : ZMod (m i) := if i.val < 2 then 210 else 0
private theorem words : ∀ i j l n, a i j * a i l * a i n = 0 := by decide
private abbrev tuples (i : J) := point (a i) (words i)
private abbrev g (i j : J) := ZMod (Nat.gcd (m i) (m j))
private abbrev left (i j : J) : ZMod (m i) →+* g i j :=
  ZMod.castHom (Nat.gcd_dvd_left _ _) _
private abbrev right (i j : J) : ZMod (m j) →+* g i j :=
  ZMod.castHom (Nat.gcd_dvd_right _ _) _
private abbrev leftMap (i j : J) : CommRingObjCat.mk (ZMod (m i)) ⟶ CommRingObjCat.mk (g i j) :=
  CommRingObjCat.Hom.mk (↾(left i j))
private abbrev rightMap (i j : J) : CommRingObjCat.mk (ZMod (m j)) ⟶ CommRingObjCat.mk (g i j) :=
  CommRingObjCat.Hom.mk (↾(right i j))

private theorem leftRead (i j : J) (c : Fin 2) :
    ((tuples i ≫ map 2 2 (leftMap i j)) ≫ coord (g i j) 2 2 c) PUnit.unit = left i j (a i c) := by
  rw [Category.assoc, map_coord 2 2 (leftMap i j), ← Category.assoc]
  change left i j ((tuples i ≫ coord (ZMod (m i)) 2 2 c) PUnit.unit) = _
  rw [point_read]

private theorem rightRead (i j : J) (c : Fin 2) :
    ((tuples j ≫ map 2 2 (rightMap i j)) ≫ coord (g i j) 2 2 c) PUnit.unit = right i j (a j c) := by
  rw [Category.assoc, map_coord 2 2 (rightMap i j), ← Category.assoc]
  change right i j ((tuples j ≫ coord (ZMod (m j)) 2 2 c) PUnit.unit) = _
  rw [point_read]

private theorem edgeAgreement : ∀ i j c, edge i j → left i j (a i c) = right i j (a j c) := by
  decide

example : FiniteCRTSparseTupleFamily m edge 2 2 PUnit := by
  refine ⟨tuples, fun i j hij ↦ ?_⟩
  apply hom_ext (g i j) 2 2
  intro c
  apply ConcreteCategory.ext_apply
  rintro ⟨⟩
  exact (leftRead i j c).trans ((edgeAgreement i j c hij).trans (rightRead i j c).symm)

example : ((tuples 0 ≫ map 2 2 (leftMap 0 1)) ≫ coord (g 0 1) 2 2 0) PUnit.unit = 2 ∧
    ((tuples 1 ≫ map 2 2 (rightMap 0 1)) ≫ coord (g 0 1) 2 2 0) PUnit.unit = 2 ∧
    ((tuples 1 ≫ map 2 2 (leftMap 1 2)) ≫ coord (g 1 2) 2 2 0) PUnit.unit = 0 ∧
    ((tuples 2 ≫ map 2 2 (rightMap 1 2)) ≫ coord (g 1 2) 2 2 0) PUnit.unit = 0 := by
  rw [leftRead, rightRead, leftRead, rightRead]
  decide

example : (tuples 0 ≫ coord (ZMod (m 0)) 2 2 0) PUnit.unit *
      (tuples 0 ≫ coord (ZMod (m 0)) 2 2 1) PUnit.unit = 12 ∧
    (tuples 1 ≫ coord (ZMod (m 1)) 2 2 0) PUnit.unit *
      (tuples 1 ≫ coord (ZMod (m 1)) 2 2 1) PUnit.unit = 20 := by
  simp only [point_read]
  decide

example : ((tuples 0 ≫ map 2 2 (leftMap 0 3)) ≫ coord (g 0 3) 2 2 0) PUnit.unit = 2 ∧
    ((tuples 3 ≫ map 2 2 (rightMap 0 3)) ≫ coord (g 0 3) 2 2 0) PUnit.unit = 0 := by
  rw [leftRead 0 3 0, rightRead 0 3 0]
  decide

example : tuples 0 ≫ map 2 2 (leftMap 0 3) ≠ tuples 3 ≫ map 2 2 (rightMap 0 3) := by
  intro h
  have eq := congrArg (fun f : PUnit ⟶ higherInfinitesimalsTuple (g 0 3) 2 2 ↦
    (f ≫ coord (g 0 3) 2 2 0) PUnit.unit) h
  rw [leftRead, rightRead] at eq
  exact (by decide : left 0 3 (a 0 0) ≠ right 0 3 (a 3 0)) eq

end HigherTupleSparseCRTObstructionTests

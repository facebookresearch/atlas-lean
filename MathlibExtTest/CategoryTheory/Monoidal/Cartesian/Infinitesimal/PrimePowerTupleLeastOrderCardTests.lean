/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleLeastOrderCard
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! Modulo four, two coordinates give three new points at order one and none at order two. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped MonObj RingObj

namespace PrimePowerTupleLeastOrderCardTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 2)
private abbrev Disk (k r : ℕ) := higherInfinitesimalsTuple A k r
private abbrev Layer (k r : ℕ) := leastOrderStratum (p := 2) (n := 2) k r

private theorem productAt {T : Type} (k : ℕ) (f : Fin (k + 1) → (T ⟶ A)) (t : T) :
    (∏ i, f i) t = ∏ i, f i t := by
  induction k with
  | zero => rw [Fin.prod_univ_one, Fin.prod_univ_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ f, Fin.prod_univ_succ (fun j ↦ f j t)]
    change f 0 t * (∏ j : Fin (k + 1), f j.succ) t = _
    rw [ih]

private theorem nativeWord {k r : ℕ} (x : Disk k r) (w : Fin (k + 1) → Fin r) :
    (∏ j, coord A k r (w j) x) = 0 := by
  have h := prod_coord A k r (𝟙 (Disk k r)) w
  simp only [Category.id_comp] at h
  rw [← productAt]
  exact ConcreteCategory.congr_hom h x

private def nativePoint {k r : ℕ} (a : Fin r → A)
    (h : ∀ w : Fin (k + 1) → Fin r, (∏ j, a (w j)) = 0) : Disk k r :=
  let q : PUnit ⟶ Disk k r := lift A k r (fun i ↦ ↾fun _ ↦ a i) (fun w ↦
    ConcreteCategory.ext_apply fun t ↦ by rw [productAt]; exact h w)
  q PUnit.unit

private theorem nativePoint_coord {k r : ℕ} (a : Fin r → A)
    (h : ∀ w : Fin (k + 1) → Fin r, (∏ j, a (w j)) = 0) (i : Fin r) :
    coord A k r i (nativePoint a h) = a i :=
  ConcreteCategory.congr_hom (lift_coord A k r _ _ i) PUnit.unit

private theorem tuple_ext {k r : ℕ} {x y : Disk k r}
    (h : ∀ i, coord A k r i x = coord A k r i y) : x = y := by
  let f : PUnit ⟶ Disk k r := ↾fun _ ↦ x
  let g : PUnit ⟶ Disk k r := ↾fun _ ↦ y
  have he : f = g := hom_ext A k r (fun i ↦ ConcreteCategory.ext_apply (fun _ ↦ h i))
  exact ConcreteCategory.congr_hom he PUnit.unit

private theorem included_coord {k l r : ℕ} (h : k ≤ l) (x : Disk k r) (i : Fin r) :
    coord A l r i (orderInclusion A r h x) = coord A k r i x :=
  ConcreteCategory.congr_hom (orderInclusion_coord A r h i) x

private theorem zero_word {r : ℕ} (x : Disk 0 r) (i : Fin r) : coord A 0 r i x = 0 := by
  have h : (∏ _ : Fin 1, coord A 0 r i x) = 0 := nativeWord x (fun _ ↦ i)
  rwa [Fin.prod_univ_one] at h

private abbrev Enumerated := {a : Fin 2 → A //
  (∀ w : Fin 2 → Fin 2, (∏ j, a (w j)) = 0) ∧ ¬ ∀ i, a i = 0}

private def enumerate : Layer 1 2 ≃ Enumerated where
  toFun x := ⟨fun i ↦ coord A 1 2 i x.val, fun w ↦ nativeWord x.val w, fun hz ↦ by
    apply x.property
    let y : Disk 0 2 := nativePoint (fun _ ↦ 0) (fun _ ↦ by simp)
    exact ⟨y, tuple_ext fun i ↦
      (included_coord (by decide : 0 ≤ 1) y i).trans ((zero_word y i).trans (hz i).symm)⟩⟩
  invFun a := ⟨nativePoint a.val a.property.1, fun h ↦ by
    obtain ⟨y, hy⟩ := h
    apply a.property.2
    intro i
    exact (nativePoint_coord a.val a.property.1 i).symm.trans
      ((congrArg (coord A 1 2 i) hy.symm).trans
        ((included_coord (by decide : 0 ≤ 1) y i).trans (zero_word y i)))⟩
  left_inv x := Subtype.ext (tuple_ext (nativePoint_coord _ (nativeWord x.val)))
  right_inv a := Subtype.ext (funext (nativePoint_coord a.val a.property.1))

-- The finite computation enumerates the original binary words and excludes the zero tuple.
example : Nat.card (Layer 1 2) = 3 := by
  rw [Nat.card_congr enumerate]
  let : DecidablePred (fun a : Fin 2 → A ↦
      (∀ w : Fin 2 → Fin 2, (∏ j, a (w j)) = 0) ∧ ¬ ∀ i, a i = 0) := fun _ ↦ inferInstance
  rw [show Nat.card Enumerated = Fintype.card Enumerated from Nat.card_eq_fintype_card]
  decide

-- Every cubic native tuple already satisfies the binary words, so the next layer is empty.
example : IsEmpty (Layer 2 2) := by
  refine ⟨fun x ↦ x.property ?_⟩
  let a : Fin 2 → A := fun i ↦ coord A 2 2 i x.val
  have h (i : Fin 2) : a i * a i * a i = 0 := by
    have hw := nativeWord x.val (fun _ ↦ i)
    simpa [a, pow_succ, mul_assoc] using hw
  have calcWord : ∀ s t : A, s * s * s = 0 → t * t * t = 0 → s * t = 0 := by decide
  have hw (w : Fin 2 → Fin 2) : (∏ j, a (w j)) = 0 := by
    simpa only [Fin.prod_univ_two] using calcWord _ _ (h (w 0)) (h (w 1))
  let y : Disk 1 2 := nativePoint a hw
  exact ⟨y, tuple_ext fun i ↦ (included_coord (by decide : 1 ≤ 2) y i).trans
    (nativePoint_coord a hw i)⟩

-- With no coordinates, even the order-zero point maps onto every native point.
example : IsEmpty (Layer 1 0) := by
  refine ⟨fun x ↦ x.property ?_⟩
  let y : Disk 0 0 := nativePoint (fun i ↦ i.elim0) (fun w ↦ (w 0).elim0)
  exact ⟨y, tuple_ext (fun i ↦ i.elim0)⟩

end PrimePowerTupleLeastOrderCardTests

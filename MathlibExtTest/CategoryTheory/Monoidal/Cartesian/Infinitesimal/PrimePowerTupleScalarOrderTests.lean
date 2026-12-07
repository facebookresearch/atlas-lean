/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleScalarOrder
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Scaling a tuple modulo sixty-four

The tuple `(2,4)` first occurs at order five. Multiplying by two gives `(4,8)`,
which first occurs at order two. Multiplying by `2^5` instead kills both coordinates.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped MonObj RingObj

namespace PrimePowerTupleScalarOrderTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 6)
private abbrev Disk (k : ℕ) := higherInfinitesimalsTuple A k 2
private def original : Fin 2 → A := ![2, 4]
private def scaled (s : ℕ) (i : Fin 2) : A := (2 : A) ^ s * original i

private theorem productAt {T : Type} (k : ℕ) (f : Fin (k + 1) → (T ⟶ A)) (t : T) :
    (∏ i, f i) t = ∏ i, f i t := by
  induction k with
  | zero => rw [Fin.prod_univ_one, Fin.prod_univ_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ f, Fin.prod_univ_succ (fun j ↦ f j t)]
    change f 0 t * (∏ j : Fin (k + 1), f j.succ) t = _
    rw [ih]

private def nativePoint (k : ℕ) (a : Fin 2 → A)
    (h : ∀ w : Fin (k + 1) → Fin 2, (∏ j, a (w j)) = 0) : PUnit ⟶ Disk k :=
  lift A k 2 (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ ConcreteCategory.ext_apply fun t ↦ by
    rw [productAt]
    exact h w)

private theorem readNative (k : ℕ) (a : Fin 2 → A)
    (h : ∀ w : Fin (k + 1) → Fin 2, (∏ j, a (w j)) = 0) (i : Fin 2) :
    coord A k 2 i (nativePoint k a h PUnit.unit) = a i :=
  ConcreteCategory.congr_hom (lift_coord A k 2 _ _ i) PUnit.unit

private theorem repeated_word_obstruction (k : ℕ) (a : Fin 2 → A)
    (hn : a 0 ^ (k + 1) ≠ 0) : ¬ ∃ z : Disk k, ∀ i, coord A k 2 i z = a i := by
  rintro ⟨z, hz⟩
  let w : Fin (k + 1) → Fin 2 := fun _ ↦ 0
  have h := prod_coord A k 2 (𝟙 (Disk k)) w
  simp only [Category.id_comp] at h
  have hv : (∏ j, coord A k 2 (w j) z) = (0 : A) := by
    rw [← productAt]
    exact ConcreteCategory.congr_hom h z
  change (∏ _ : Fin (k + 1), coord A k 2 0 z) = 0 at hv
  rw [hz 0, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hv
  exact hn hv

private theorem originalWords : ∀ w : Fin 6 → Fin 2, (∏ j, original (w j)) = 0 := by decide
private theorem scaledWords : ∀ w : Fin 3 → Fin 2, (∏ j, scaled 1 (w j)) = 0 := by decide
private theorem saturatedWords : ∀ w : Fin 1 → Fin 2, (∏ j, scaled 5 (w j)) = 0 := by decide

/-- Directly read the original coordinates at order five and rule out order four. -/
example : coord A 5 2 0 (nativePoint 5 original originalWords PUnit.unit) = 2 ∧
    coord A 5 2 1 (nativePoint 5 original originalWords PUnit.unit) = 4 ∧
    ¬ (∃ z : Disk 4, ∀ i, coord A 4 2 i z = original i) :=
  ⟨(readNative 5 original originalWords 0).trans (by decide),
    (readNative 5 original originalWords 1).trans (by decide),
    repeated_word_obstruction 4 original (by decide)⟩

private abbrev after := nativePoint 2 (scaled 1) scaledWords PUnit.unit

/-- The scaled order-two lift has coordinates four and eight, and its mixed word vanishes. -/
example : coord A 2 2 0 after = 4 ∧ coord A 2 2 1 after = 8 ∧
    (∏ j, coord A 2 2 ((![0, 1, 0] : Fin 3 → Fin 2) j) after) = 0 := by
  simp only [after, readNative]
  decide

example : ¬ ∃ z : Disk 1, ∀ i, coord A 1 2 i z = scaled 1 i :=
  repeated_word_obstruction 1 (scaled 1) (by decide)

/-- At saturation the entire scaled tuple is realized in order zero. -/
example : ∃ z : Disk 0, (∀ i, coord A 0 2 i z = scaled 5 i) ∧
    (∀ i, coord A 0 2 i z = 0) := by
  refine ⟨nativePoint 0 (scaled 5) saturatedWords PUnit.unit,
    readNative 0 (scaled 5) saturatedWords, fun i ↦ ?_⟩
  exact (readNative 0 (scaled 5) saturatedWords i).trans ((by decide : ∀ j, scaled 5 j = 0) i)

example : commonPrimePowerThreshold (scaled 1) = 2 := by
  have ht : commonPrimePowerThreshold original = 1 := by decide
  exact (commonPrimePowerThreshold_mul_pow (p := 2) (n := 6) Nat.prime_two 1 original).trans
    (congrArg (fun t ↦ min 6 (1 + t)) ht)

example : ∃ z : Disk 2, ∀ i, coord A 2 2 i z = scaled 1 i := by
  have ht : commonPrimePowerThreshold original = 1 := by decide
  apply (exists_coord_mul_primePow_iff (p := 2) (n := 6) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    Nat.prime_two 1 2 original).mpr
  rw [ht]
  decide

/-- Empty arity is saturated for every exponent. -/
example (s : ℕ) : commonPrimePowerThreshold
    (fun i : Fin 0 ↦ (2 : A) ^ s * (i.elim0 : A)) = 6 :=
  (commonPrimePowerThreshold_eq_top_iff Nat.prime_two _).mpr fun i ↦ i.elim0

end PrimePowerTupleScalarOrderTests

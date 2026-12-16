/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPaddedLookup
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPreservedNatOrder
public import Mathlib.Data.Fin.VecNotation

/-!
# Compare two indexed original natural-number labels

Two exact lookups load the raw bit words of labels at the supplied physical
indices. The decoded naturals are compared, not their raw representations.
Both tables, index words and scratch stacks are preserved in the result.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- First input table and physical index, with raw output in stack 4.
def firstLabelSlots : Fin 6 ↪ Fin 11 := ⟨![0, 1, 4, 6, 7, 8], by decide⟩

-- Second input table and physical index, with raw output in stack 5.
def secondLabelSlots : Fin 6 ↪ Fin 11 := ⟨![2, 3, 5, 6, 7, 8], by decide⟩

-- Compare the two raw labels using the reused lookup scratch.
def indexedLabelOrderSlots : Fin 7 ↪ Fin 11 := ⟨![4, 5, 6, 7, 8, 9, 10], by decide⟩

/-- **Return whether the two original labels have the same decoded natural value.**

Source: derived here. -/
noncomputable def stackSameIndexedLabel (k : Fin 11 ↪ K) : Program K Bool :=
  bind (peekIndexedFrame (firstLabelSlots.trans k)) fun _ =>
    bind (peekIndexedFrame (secondLabelSlots.trans k)) fun _ =>
      bind (preservedNatOrder (indexedLabelOrderSlots.trans k)) fun o =>
        bind (clear (k 4)) fun _ => bind (clear (k 5)) fun _ => pure (decide (o = .eq))

-- The upper bound for a lookup in a table of length L at physical index i.
def indexedLabelReadCost (L i : ℕ) : ℕ := 3 * L + 2 * i + 5 + (i + 1) * (2 * L + 7)

/-- **Actual polynomial-time comparison of two labels at existing positions.** The result
is exact for arbitrary raw representations of both decoded natural labels.

Source: derived here. -/
theorem stackSameIndexedLabel_run (k : Fin 11 ↪ K) (S : Store K)
    (xs ys : List ℕ) (i j a b : ℕ)
    (hx : bitDecode (α := List ℕ) (S (k 0)) = some xs) (hi : (S (k 1)).length = i)
    (hy : bitDecode (α := List ℕ) (S (k 2)) = some ys) (hj : (S (k 3)).length = j)
    (ha : xs[i]? = some a) (hb : ys[j]? = some b)
    (he : ∀ l : Fin 11, 4 ≤ l.val → S (k l) = []) :
    let L := (S (k 0)).length
    let M := (S (k 2)).length
    Works (stackSameIndexedLabel k) (indexedLabelReadCost L i + (indexedLabelReadCost M j +
      (5 * (L + M) + 13 + (L + 1 + (M + 1 + 1))))) S (some (decide (a = b), S)) := by
  let L := (S (k 0)).length
  let M := (S (k 2)).length
  let P := peekIndexedFrame (firstLabelSlots.trans k)
  let Q := peekIndexedFrame (secondLabelSlots.trans k)
  let R := preservedNatOrder (indexedLabelOrderSlots.trans k)
  have hi' : xs[(S (k 1)).length]? = some a := by rwa [hi]
  obtain ⟨x, hxVal, hxLen, hp⟩ := peekNatTable_run (firstLabelSlots.trans k) S xs a hx hi'
    (he 4 (by decide)) (he 6 (by decide)) (he 7 (by decide)) (he 8 (by decide))
  let T := update S (k 4) x
  change Works P (indexedLabelReadCost L (S (k 1)).length) S (some ((), T)) at hp
  rw [hi] at hp
  have hT {l : Fin 11} (hl : l ≠ 4) : T (k l) = S (k l) := update_of_ne (k.injective.ne hl) _ _
  have hT2 : T (k 2) = S (k 2) := hT (by decide)
  have hT3 : T (k 3) = S (k 3) := hT (by decide)
  have hy' : bitDecode (α := List ℕ) (T (k 2)) = some ys := by rwa [hT2]
  have hj' : ys[(T (k 3)).length]? = some b := by rwa [hT3, hj]
  obtain ⟨y, hyVal, hyLen, hq⟩ := peekNatTable_run (secondLabelSlots.trans k) T ys b hy' hj'
    ((hT (by decide)).trans (he 5 (by decide))) ((hT (by decide)).trans (he 6 (by decide)))
    ((hT (by decide)).trans (he 7 (by decide))) ((hT (by decide)).trans (he 8 (by decide)))
  let U := update T (k 5) y
  change Works Q (indexedLabelReadCost (T (k 2)).length (T (k 3)).length) T (some ((), U)) at hq
  rw [hT2, hT3, hj] at hq
  have hU {l : Fin 11} (h4 : l ≠ 4) (h5 : l ≠ 5) : U (k l) = S (k l) :=
    (update_of_ne (k.injective.ne h5) _ _).trans (hT h4)
  have h45 : k 4 ≠ k 5 := k.injective.ne (by decide)
  have hU4 : U (k 4) = x := (update_of_ne h45 _ _).trans (update_self _ _ _)
  have hU5 : U (k 5) = y := update_self _ _ _
  have hr := preservedNatOrder_run (indexedLabelOrderSlots.trans k) U
    ((hU (by decide) (by decide)).trans (he 6 (by decide)))
    ((hU (by decide) (by decide)).trans (he 7 (by decide)))
    ((hU (by decide) (by decide)).trans (he 8 (by decide)))
    ((hU (by decide) (by decide)).trans (he 9 (by decide)))
    ((hU (by decide) (by decide)).trans (he 10 (by decide)))
  change Works R (5 * ((U (k 4)).length + (U (k 5)).length) + 13) U
    (some (compare (decodeNat (U (k 4))) (decodeNat (U (k 5))), U)) at hr
  rw [hU4, hU5, hxVal, hyVal] at hr
  have hxL : x.length ≤ L := hxLen
  have hyM : y.length ≤ M := by
    change y.length ≤ (T (k 2)).length at hyLen
    rwa [hT2] at hyLen
  have hR : Works R (5 * (L + M) + 13) U (some (compare a b, U)) := hr.mono (by omega)
  let V := update U (k 4) []
  have hV5 : V (k 5) = y := (update_of_ne h45.symm _ _).trans hU5
  have hEnd : update V (k 5) [] = S := by
    funext l
    by_cases hl5 : l = k 5
    · subst l
      simp only [update_self, he 5 (by decide)]
    by_cases hl4 : l = k 4
    · subst l
      simp only [V, update_of_ne hl5, update_self, he 4 (by decide)]
    simp only [V, U, T, update_of_ne hl4, update_of_ne hl5]
  have hClearX := clear_run (k 4) U
  rw [hU4] at hClearX
  have hClearY := clear_run (k 5) V
  rw [hV5, hEnd] at hClearY
  let finish (o : Ordering) : Program K Bool := pure (decide (o = .eq))
  let cleanY (o : Ordering) := bind (clear (k 5)) fun _ => finish o
  let clean (o : Ordering) := bind (clear (k 4)) fun _ => cleanY o
  have hEq : decide (compare a b = .eq) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Nat.compare_eq_eq]
  have hFinish : Works (finish (compare a b)) 1 S (some (decide (a = b), S)) := by
    rw [← hEq]
    exact pure_run _ S
  have hClean := bind_some (q := fun _ : Unit => cleanY (compare a b))
    (hClearX.mono (Nat.add_le_add_right hxL 1))
    (bind_some (q := fun _ : Unit => finish (compare a b))
      (hClearY.mono (Nat.add_le_add_right hyM 1)) hFinish)
  exact bind_some (q := fun _ : Unit => bind Q fun _ => bind R clean) hp
    (bind_some (q := fun _ : Unit => bind R clean) hq (bind_some (q := clean) hR hClean))

end Cslib.Complexity.PolynomialEncoding.StackWords

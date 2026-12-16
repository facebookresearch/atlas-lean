/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackBinaryListLength

/-!
# Prepare both representations of a decoded natural-list length

Check framing on a copy of the original raw table. Keep the physical count
and convert a disposable copy to its canonical binary word. This preserves
the original label word, including the raw representation of each value.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Count the copied list at slot 3, leaving the physical count at slot 2.
def prepareCountListCore (k : Fin 6 ↪ K) : Program K Unit :=
  countNatList (k 3) (k 4) (k 2) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide))

/-- **Keep the original list and emit its canonical binary and physical lengths.**
The raw table is at 0, binary length at 1, and physical length at 2.

Source: derived here. -/
noncomputable def prepareNatListCounts (k : Fin 6 ↪ K) : Program K Unit :=
  bind (copy (k 0) (k 3) (k 4)) fun _ =>
    bind (prepareCountListCore k) fun _ =>
      bind (copy (k 2) (k 5) (k 4)) fun _ => countIntoBinary (k 5) (k 1) (k 4)

/-- **The polynomial cost of counting a raw list while preserving both output measures.**

Source: derived here. -/
def prepareNatListCountsCost (L : ℕ) : ℕ :=
  2 * L + 2 + (4 * L + 2 + (2 * L + 2 + ((L + 1) * (2 * L + 4))))

/-- **Actual run for both counts of the original raw list.** Malformed list framing rejects.
Scratch and the original raw input are otherwise preserved exactly.

Source: derived here. -/
theorem prepareNatListCounts_run (k : Fin 6 ↪ K) (S : Store K)
    (he : ∀ i : Fin 6, i ≠ 0 → S (k i) = []) :
    Works (prepareNatListCounts k) (prepareNatListCountsCost (S (k 0)).length) S
      ((bitDecode (α := List ℕ) (S (k 0))).map fun xs =>
        ((), setTwo S (k 1) (k 2) (encodeNat xs.length) (List.replicate xs.length true))) := by
  let L := (S (k 0)).length
  let T := update S (k 3) (S (k 0))
  let P := copy (k 0) (k 3) (k 4)
  let Q := prepareCountListCore k
  let R := copy (k 2) (k 5) (k 4)
  let W := countIntoBinary (k 5) (k 1) (k 4)
  let tail (_ : Unit) := bind R (fun _ => W)
  let afterCopy (_ : Unit) := bind Q tail
  have hT {i : Fin 6} (hi : i ≠ 3) : T (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
  have hP : Works P (2 * L + 2) S (some ((), T)) := by
    have h := copy_run (k 0) (k 3) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 4 (by decide))
    simpa only [he 3 (by decide), List.append_nil] using h
  have hq := countNatList_run (k 3) (k 4) (k 2) (k.injective.ne (by decide))
    (k.injective.ne (by decide)) (k.injective.ne (by decide)) T
    ((hT (by decide)).trans (he 4 (by decide))) ((hT (by decide)).trans (he 2 (by decide)))
  have hT3 : T (k 3) = S (k 0) := update_self _ _ _
  rw [hT3] at hq
  change Works Q (4 * L + 2) T
    ((bitDecode (α := List ℕ) (S (k 0))).map fun xs =>
      ((), setTwo T (k 3) (k 2) [] (List.replicate xs.length true))) at hq
  change Works (bind P afterCopy) (prepareNatListCountsCost L) S _
  cases hRaw : bitDecode (α := List ℕ) (S (k 0)) with
  | none =>
    rw [hRaw, Option.map_none] at hq
    have H := bind_some (q := afterCopy) hP (bind_none (q := tail) hq)
    exact H.mono (by dsimp only [prepareNatListCountsCost]; omega)
  | some xs =>
    let n := xs.length
    let count := List.replicate n true
    let U := update S (k 2) count
    let V := update U (k 5) count
    have hCard : n ≤ L := decoded_list_length_le hRaw
    have heq : setTwo T (k 3) (k 2) [] count = U := by
      have hReset : update T (k 3) [] = S := by
        unfold T
        rw [update_idem, ← he 3 (by decide), update_eq_self]
      unfold setTwo
      rw [hReset]
    rw [hRaw, Option.map_some, heq] at hq
    have hU {i : Fin 6} (hi : i ≠ 2) : U (k i) = S (k i) :=
      update_of_ne (k.injective.ne hi) _ _
    have hU2 : U (k 2) = count := update_self _ _ _
    have hU4 : U (k 4) = [] := (hU (by decide)).trans (he 4 (by decide))
    have hU5 : U (k 5) = [] := (hU (by decide)).trans (he 5 (by decide))
    have hr := copy_run (k 2) (k 5) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) U hU4
    have hR : Works R (2 * L + 2) U (some ((), V)) := by
      have H : Works R (2 * n + 2) U (some ((), V)) := by
        simpa only [hU2, hU5, List.append_nil, count, List.length_replicate] using hr
      exact H.mono (by omega)
    have hV {i : Fin 6} (hi : i ≠ 5) : V (k i) = U (k i) :=
      update_of_ne (k.injective.ne hi) _ _
    have hV1 : V (k 1) = encodeNat 0 :=
      (hV (by decide)).trans ((hU (by decide)).trans (he 1 (by decide)))
    have hV4 : V (k 4) = [] := (hV (by decide)).trans hU4
    have hV5 : V (k 5) = count := update_self _ _ _
    have hW := countIntoBinary_run (k 5) (k 1) (k 4) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) V 0 hV1 hV4
    have hStore : setTwo V (k 5) (k 1) [] (encodeNat n) =
        setTwo S (k 1) (k 2) (encodeNat n) count := by
      have hReset : update V (k 5) [] = U := by
        unfold V
        rw [update_idem, ← hU5, update_eq_self]
      unfold setTwo
      rw [hReset]
      unfold U
      funext i
      by_cases hi : i = k 1
      · subst i
        have hn : k 1 ≠ k 2 := k.injective.ne (by decide)
        simp only [update_self, update_of_ne hn]
      by_cases hj : i = k 2
      · subst i
        simp only [update_self, update_of_ne hi]
      simp only [update_of_ne hi, update_of_ne hj]
    have hW' : Works W ((n + 1) * (2 * n + 4)) V
        (some ((), setTwo S (k 1) (k 2) (encodeNat n) count)) := by
      simpa only [W, hV5, count, List.length_replicate, show V (k 1) = [] from hV1,
        List.length_nil, Nat.zero_add, Nat.add_zero, hStore] using hW
    have hbW := Nat.mul_le_mul (Nat.add_le_add_right hCard 1) (show 2 * n + 4 ≤ 2 * L + 4 by omega)
    exact bind_some (q := afterCopy) hP
      (bind_some (q := tail) hq (bind_some (q := fun _ : Unit => W) hR (hW'.mono hbW)))

end Cslib.Complexity.PolynomialEncoding.StackWords

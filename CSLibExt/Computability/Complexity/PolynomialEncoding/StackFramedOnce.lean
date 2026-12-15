/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameSearch
public import Mathlib.Data.Fin.VecNotation
public import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Data.List.Count

/-!
# Check exactly one occurrence in a framed word list

Search twice on a disposable copy of the table. The first search checks
that the needle occurs; the second checks that the untouched suffix after
the first match contains no further occurrence. The original table and
needle are restored.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability MetaMathlibExt BitstringEncoding TM2Program StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **A first match returns exactly the uninspected suffix.** The occurrence count splits
into one for the first hit (if any) and the occurrences in the returned suffix.

Source: derived here. -/
theorem framedWordSearch_suffix (needle : List Bool) (ws : List (List Bool)) :
    ∃ (hit : Bool) (tail : List (List Bool)),
      framedWordSearch needle (ws.map delimit).flatten = some (hit, (tail.map delimit).flatten) ∧
      hit = decide (needle ∈ ws) ∧ tail.count needle + hit.toNat = ws.count needle ∧
      (tail.map delimit).flatten.length ≤ (ws.map delimit).flatten.length := by
  induction ws with
  | nil =>
    refine ⟨false, [], ?_, by simp, by simp, le_rfl⟩
    rw [framedWordSearch]
    rfl
  | cons w ws ih =>
    have hn : delimit w ++ (ws.map delimit).flatten ≠ [] := by cases w <;> simp [delimit]
    have hStep : framedWordSearch needle ((w :: ws).map delimit).flatten =
        if w = needle then some (true, (ws.map delimit).flatten) else
          framedWordSearch needle (ws.map delimit).flatten := by
      rw [List.map_cons, List.flatten_cons, framedWordSearch, ite_eq_right hn, undelimit_delimit]
    have hLen : (ws.map delimit).flatten.length ≤ ((w :: ws).map delimit).flatten.length := by
      simp only [List.map_cons, List.flatten_cons, List.length_append]
      exact Nat.le_add_left _ _
    by_cases h : w = needle
    · subst w
      exact ⟨true, ws, by simp only [hStep, ite_true], by simp, by simp, hLen⟩
    · obtain ⟨hit, tail, ht, hr, hc, hl⟩ := ih
      have h' : needle ≠ w := Ne.symm h
      refine ⟨hit, tail, ?_, ?_, ?_, hl.trans hLen⟩
      · simp only [hStep, ite_eq_right h, ht]
      · simpa only [List.mem_cons, h', false_or] using hr
      · simpa [List.count_cons, h, h'] using hc

-- Search the copied list at stack 2, preserving the original list at stack 0.
def singletonSearchSlots : Fin 6 ↪ Fin 7 := ⟨![2, 1, 3, 4, 5, 6], by decide⟩

/-- **Return whether a framed list contains exactly one occurrence of the needle.** The
list, needle and private workspace are unchanged after a successful check.

Source: derived here. -/
noncomputable def stackFramedOnce (k : Fin 7 ↪ K) : Program K Bool :=
  let search := findFrameWord (singletonSearchSlots.trans k)
  bind (copy (k 0) (k 2) (k 3)) fun _ =>
    bind search fun first => bind search fun second =>
      bind (clear (k 2)) fun _ => pure (first && !second)

-- The checked two searches are bounded by the original list and needle lengths.
def stackFramedOnceCost (L N : ℕ) : ℕ :=
  let B := (L + 1) * (2 * L + 3 * N + 8)
  2 * L + 2 + (B + (B + (L + 1 + 1)))

/-- **Actual polynomial runtime and exact multiplicity for a valid framed list.** Only
physical word lengths enter the bound.

Source: derived here. -/
theorem stackFramedOnce_run (k : Fin 7 ↪ K) (S : Store K) (ws : List (List Bool))
    (hw : S (k 0) = (ws.map delimit).flatten)
    (he : ∀ i : Fin 7, 2 ≤ i.val → S (k i) = []) :
    Works (stackFramedOnce k) (stackFramedOnceCost (S (k 0)).length (S (k 1)).length) S
      (some (decide (ws.count (S (k 1)) = 1), S)) := by
  let L := (S (k 0)).length
  let N := (S (k 1)).length
  let B := (L + 1) * (2 * L + 3 * N + 8)
  let word := S (k 1)
  let P := copy (k 0) (k 2) (k 3)
  let ks := singletonSearchSlots.trans k
  let Q := findFrameWord ks
  let U := update S (k 2) (S (k 0))
  have hp : Works P (2 * L + 2) S (some ((), U)) := by
    have h := copy_run (k 0) (k 2) (k 3) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S (he 3 (by decide))
    simpa only [he 2 (by decide), List.append_nil] using h
  obtain ⟨first, tail, hSearch, hFirst, hCount, hTailLen⟩ := framedWordSearch_suffix word ws
  obtain ⟨second, suffix, hSearch₂, hSecond, _, hSuffixLen⟩ := framedWordSearch_suffix word tail
  let T := update S (k 2) (tail.map delimit).flatten
  let V := update S (k 2) (suffix.map delimit).flatten
  have hPrep (s : List Bool) :
      Works Q ((s.length + 1) * (2 * s.length + 3 * N + 8)) (update S (k 2) s)
        ((framedWordSearch word s).map fun (res, rest) => (res, update S (k 2) rest)) := by
    let A := update S (k 2) s
    have hA {i : Fin 7} (hi : i ≠ 2) : A (k i) = S (k i) := update_of_ne (k.injective.ne hi) _ _
    have h2 : A (k 2) = s := update_self _ _ _
    have h := findFrameWord_run ks A
      ((hA (by decide)).trans (he 3 (by decide))) ((hA (by decide)).trans (he 4 (by decide)))
      ((hA (by decide)).trans (he 5 (by decide))) ((hA (by decide)).trans (he 6 (by decide)))
    change Works Q
      (((A (k 2)).length + 1) * (2 * (A (k 2)).length + 3 * (A (k 1)).length + 8)) A
      ((framedWordSearch (A (k 1)) (A (k 2))).map fun (res, rest) =>
        (res, update A (k 2) rest)) at h
    rw [h2, hA (i := 1) (by decide)] at h
    simpa only [A, update_idem] using h
  have hq₁ : Works Q B U (some (first, T)) := by
    have h := hPrep (S (k 0))
    rw [show framedWordSearch word (S (k 0)) = some (first, (tail.map delimit).flatten) by
      rw [hw, hSearch]] at h
    exact h
  have hTL : (tail.map delimit).flatten.length ≤ L := by
    dsimp only [L]
    rw [hw]
    exact hTailLen
  have hq₂ : Works Q B T (some (second, V)) := by
    have h := hPrep (tail.map delimit).flatten
    rw [hSearch₂] at h
    have hB : ((tail.map delimit).flatten.length + 1) *
        (2 * (tail.map delimit).flatten.length + 3 * N + 8) ≤ B :=
      Nat.mul_le_mul (Nat.add_le_add_right hTL 1) (by omega)
    exact h.mono hB
  have hClear := clear_run (k 2) V
  have hRestore : update V (k 2) [] = S := by
    unfold V
    rw [update_idem, ← he 2 (by decide), update_eq_self]
  rw [show V (k 2) = (suffix.map delimit).flatten from update_self _ _ _, hRestore] at hClear
  have hClear' : Works (clear (k 2)) (L + 1) V (some ((), S)) :=
    hClear.mono (Nat.add_le_add_right (hSuffixLen.trans hTL) 1)
  have hAnswer : (first && !second) = decide (ws.count word = 1) := by
    have hf : first = true ↔ 0 < ws.count word := by
      rw [hFirst, decide_eq_true_eq, List.count_pos_iff]
    have hs : second = false ↔ tail.count word = 0 := by
      rw [hSecond, decide_eq_false_iff_not, List.count_eq_zero]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hf, hs]
    by_cases hp : 0 < ws.count word
    · have hCount' : tail.count word + 1 = ws.count word := by
        simpa only [hf.mpr hp, Bool.toNat_true] using hCount
      omega
    · omega
  let done (first second : Bool) := bind (clear (k 2)) fun _ => pure (first && !second)
  let afterFirst (first : Bool) := bind Q (done first)
  let afterCopy (_ : Unit) := bind Q afterFirst
  have hEnd : Works (pure (first && !second) : Program K Bool) 1 S
      (some (decide (ws.count word = 1), S)) := by
    rw [← hAnswer]
    exact pure_run _ S
  exact bind_some (q := afterCopy) hp
    (bind_some (q := afterFirst) hq₁
      (bind_some (q := done first) hq₂
        (bind_some (q := fun _ : Unit => pure (first && !second)) hClear' hEnd)))

/-- **Canonical natural lists are the framed list of their raw canonical payloads.**

Source: derived here. -/
theorem bitEncode_nat_list_eq_frames (xs : List ℕ) :
    bitEncode xs = ((xs.map encodeNat).map delimit).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode xs =
      delimit (encodeNat x) ++ ((xs.map encodeNat).map delimit).flatten
    rw [BinaryNatEncoding.bitEncode_nat, ih]

/-- **The exact-once machine counts a natural in a canonical natural list.**

Source: derived here. -/
theorem stackFramedOnceNat_run (k : Fin 7 ↪ K) (S : Store K) (xs : List ℕ) (x : ℕ)
    (h0 : S (k 0) = bitEncode xs) (h1 : S (k 1) = encodeNat x)
    (he : ∀ i : Fin 7, 2 ≤ i.val → S (k i) = []) :
    Works (stackFramedOnce k) (stackFramedOnceCost (S (k 0)).length (S (k 1)).length) S
      (some (decide (xs.count x = 1), S)) := by
  have hInj : Injective encodeNat := fun _ _ h => by
    simpa only [decode_encodeNat] using congrArg decodeNat h
  have h := stackFramedOnce_run k S (xs.map encodeNat)
    (h0.trans (bitEncode_nat_list_eq_frames xs)) he
  simpa only [h1, List.count_map_of_injective xs encodeNat hInj x] using h

end Cslib.Complexity.PolynomialEncoding.StackWords

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSkipRingSize

/-!
# Bounded lookup of a variable's vertex-block prefix

Use the generated compact ordinal as a unary loop bound. Skip that many size frames, adding
three vertices for each junction. The remaining frames start at the requested variable, and
the accumulator holds its exact numeric vertex offset.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The ordinal and done counter occupy slots 5–6, outside the five-frame workspace. -/
noncomputable def skipEarlierRings (l : Fin 7 ↪ K) : Program K Unit :=
  forUnary (l 5) (l 6) (skipRingSize ((Fin.castLEEmb (by decide : 5 ≤ 7)).trans l))

/-- The remaining ordered size word and the exact prefix sum within the vertex numbering. -/
def skipRingPrefixStore (l : Fin 7 ↪ K) (S : Store K) (sizes : List ℕ) (b i : ℕ) : Store K :=
  setTwo S (l 0) (l 3) (ringCountsWord (sizes.drop i)) (cnt true (b + 3 * (sizes.take i).sum))

/-- Dropping any prefix of counts cannot increase the framed size of the table. -/
theorem ringCountsWord_drop_length_le (sizes : List ℕ) (i : ℕ) :
    (ringCountsWord (sizes.drop i)).length ≤ (ringCountsWord sizes).length :=
  ((List.drop_sublist i sizes).flatMap _).length_le

/-- The ordinal lookup preserves both counters at exit and leaves the exact suffix and vertex
prefix sum. The time is polynomial in the encoded size word and the compact ordinal. -/
theorem skipEarlierRings_run (l : Fin 7 ↪ K) (S : Store K) (sizes : List ℕ) (b k N : ℕ)
    (hk : k ≤ sizes.length) (h₀ : S (l 0) = ringCountsWord sizes) (hN : (S (l 0)).length ≤ N)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (h₃ : S (l 3) = cnt true b) (h₄ : S (l 4) = [])
    (h₅ : S (l 5) = cnt true k) (h₆ : S (l 6) = []) :
    Works (skipEarlierRings l) (k * (8 * N + 11) + k + 2) S
      (some ((), skipRingPrefixStore l S sizes b k)) := by
  let p := (Fin.castLEEmb (by decide : 5 ≤ 7)).trans l
  let P (i : ℕ) (T : Store K) :=
    ∀ x, x ≠ l 5 → x ≠ l 6 → T x = skipRingPrefixStore l S sizes b i x
  have ne {a c : Fin 7} (h : a ≠ c) : l a ≠ l c := fun e => h (l.injective e)
  have hInv (i : ℕ) (A T : Store K) (h : ∀ x, x ≠ l 5 → x ≠ l 6 → T x = A x) :
      P i A → P i T := fun ha x hx₅ hx₆ => (h x hx₅ hx₆).trans (ha x hx₅ hx₆)
  have hBody (i : ℕ) (hi : i < k) (T : Store K) (_ : T (l 5) = cnt true (k - 1 - i))
      (_ : T (l 6) = cnt true (i + 1)) (ht : P i T) :
      ∃ U, Works (skipRingSize p) (8 * N + 10) T (some ((), U)) ∧ T (l 5) = U (l 5) ∧
        T (l 6) = U (l 6) ∧ P (i + 1) U := by
    have hlt : i < sizes.length := hi.trans_le hk
    let m := sizes[i]
    let b' := b + 3 * (sizes.take i).sum
    let U := setTwo T (l 0) (l 3) (ringCountsWord (sizes.drop (i + 1))) (cnt true (b' + 3 * m))
    have hDrop : sizes.drop i = m :: sizes.drop (i + 1) := List.drop_eq_getElem_cons hlt
    have hp₀ : T (p 0) = ringCountsWord (m :: sizes.drop (i + 1)) := by
      change T (l 0) = _
      rw [ht _ (ne (by decide)) (ne (by decide))]
      simp [skipRingPrefixStore, setTwo, hDrop]
    have hp₁ : T (p 1) = [] := by
      change T (l 1) = []
      rw [ht _ (ne (by decide)) (ne (by decide))]
      simp [skipRingPrefixStore, setTwo, h₁]
    have hp₂ : T (p 2) = [] := by
      change T (l 2) = []
      rw [ht _ (ne (by decide)) (ne (by decide))]
      simp [skipRingPrefixStore, setTwo, h₂]
    have hp₃ : T (p 3) = cnt true b' := by
      change T (l 3) = _
      rw [ht _ (ne (by decide)) (ne (by decide))]
      exact update_self _ _ _
    have hp₄ : T (p 4) = [] := by
      change T (l 4) = []
      rw [ht _ (ne (by decide)) (ne (by decide))]
      simp [skipRingPrefixStore, setTwo, h₄]
    have hr := skipRingSize_run p T b' m (sizes.drop (i + 1)) hp₀ hp₁ hp₂ hp₃ hp₄
    have hlen : (T (p 0)).length ≤ N := by
      rw [hp₀, ← hDrop]
      exact (ringCountsWord_drop_length_le sizes i).trans (h₀ ▸ hN)
    have hSize : m ≤ N := by
      rw [hp₀] at hlen
      change (delimit (cnt true m) ++ ringCountsWord (sizes.drop (i + 1))).length ≤ N at hlen
      simp only [List.length_append, length_delimit, cnt, List.length_replicate] at hlen
      omega
    refine ⟨U, hr.mono (by omega), ?_, ?_, ?_⟩
    · simp [U, setTwo]
    · simp [U, setTwo]
    · have hOff : b' + 3 * m = b + 3 * (sizes.take (i + 1)).sum := by
        simp only [b', List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_cons,
          List.sum_nil, Nat.add_zero, Nat.mul_add, ← Nat.add_assoc, m]
      intro x hx₅ hx₆
      by_cases hx₀ : x = l 0
      · subst x; simp [U, setTwo, skipRingPrefixStore]
      by_cases hx₃ : x = l 3
      · subst x; simp [U, setTwo, skipRingPrefixStore, hOff]
      simp only [U, setTwo, skipRingPrefixStore, update_of_ne hx₀, update_of_ne hx₃]
      have hh := ht x hx₅ hx₆
      simpa only [skipRingPrefixStore, setTwo, update_of_ne hx₀, update_of_ne hx₃] using hh
  have hStep (i : ℕ) (hi : i < k) (T : Store K) (hc : T (l 5) = cnt true (k - 1 - i))
      (hd : T (l 6) = cnt true (i + 1)) (hp : P i T) :
      ∃ U, Works (skipRingSize p) (8 * N + 10) T (some ((), U)) ∧ U (l 5) = T (l 5) ∧
        U (l 6) = T (l 6) ∧ P (i + 1) U := by
    obtain ⟨U, hr, hu₅, hu₆, hu⟩ := hBody i hi T hc hd hp
    exact ⟨U, hr, hu₅.symm, hu₆.symm, hu⟩
  have hInit : P 0 S := by
    intro x _ _
    simp only [skipRingPrefixStore, List.drop_zero, List.take_zero, List.sum_nil, Nat.mul_zero,
      Nat.add_zero, setTwo, ← h₀, update_eq_self, ← h₃]
  have h := forUnary_run (l 5) (l 6) (ne (by decide)) (skipRingSize p) k (8 * N + 10) P hInv
    hStep S h₅ h₆ hInit
  refine h.weaken le_rfl (fun r T hr => ?_)
  obtain ⟨rfl, ht₅, ht₆, ht⟩ := hr
  apply congrArg (fun U : Store K => some ((), U))
  funext x
  by_cases hx₅ : x = l 5
  · subst x
    simp [skipRingPrefixStore, setTwo, ht₅, h₅]
  by_cases hx₆ : x = l 6
  · subst x
    simp [skipRingPrefixStore, setTwo, ht₆, h₆]
  exact ht x hx₅ hx₆

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

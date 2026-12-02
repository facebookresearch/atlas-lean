/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterSevenCycle

open MetaMathlibExt

-- With the smallest parameters the middle block is empty. Read index 9 from the
-- seed, then compute the next two terms from the public recurrence.
example :
    let init : List ℤ := [1, 2, 3, 4, 5, 6, 7, 6, 12, 12, 5]
    threeTermHofstadterTerm true init 9 = some 12 ∧
      threeTermHofstadterNext true init.toArray = some 7 ∧
      threeTermHofstadterNext true (init.toArray.push 7) = some 13 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [threeTermHofstadterTerm_of_le_length _ _ (by decide),
      threeTermHofstadterLookup_of_pos _ _ (by decide)]
    decide
  · rw [threeTermHofstadterNext_eq _ _ (b₁ := 5) (b₂ := 12) (b₃ := 12)] <;>
      simp (disch := decide) only [threeTermHofstadterLookup_of_pos,
        threeTermHofstadterLookup_true_of_nonpos] <;> decide
  · rw [threeTermHofstadterNext_eq _ _ (b₁ := 7) (b₂ := 5) (b₃ := 12)] <;>
      simp (disch := decide) only [threeTermHofstadterLookup_of_pos] <;> decide

-- At the inclusive endpoint of the second full cycle, the middle seed is still arbitrary.
example (x : ℤ) :
    threeTermHofstadterTerm true
      ((List.range 17).map (fun i : ℕ => (i : ℤ) + 1) ++ [6] ++ [x] ++ [32, 34, 15]) 36 =
      some 15 := by
  exact threeTermHofstadter_sevenCycle (K := 17) (c := 2) (γ := 2) (lam := 0) (mu := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [x] rfl 1 6 (by decide) (by decide) (by decide)

-- A concrete trace from the actual linear seed, checked one transition at a time.
-- The final seven entries should be the full block ending at 2 * 74 + 2.
private def seed74 : List ℤ := (List.range 74).map fun i : ℕ => (i : ℤ) + 1

private def trace74 : List ℤ :=
  [6, 75, 76, 77, 9, 78, 79, 80, 12, 81, 82, 83, 15, 84, 85, 17,
    87, 18, 87, 89, 90, 22, 21, 159, 153, 9, 18, 168, 171, 83, 22, 104,
    109, 87, 27, 36, 111, 158, 78, 39, 112, 118, 82, 42, 114, 121, 16, 113,
    121, 101, 40, 113, 55, 172, 90, 46, 123, 134, 25, 38, 58, 347, 162, 78,
    61, 71, 211, 150, 72, 72, 146, 148, 7, 213, 151, 72]

private def tracePrefix74 (d : ℕ) : Array ℤ := (seed74 ++ trace74.take d).toArray

private theorem size_tracePrefix74 {d : ℕ} (hd : d ≤ 76) :
    (tracePrefix74 d).size = 74 + d := by
  simp [tracePrefix74, show seed74.length = 74 by simp [seed74],
    show trace74.length = 76 from rfl, Nat.min_eq_left hd]

private def readTrace (xs : List ℤ) (j : ℤ) : Option ℤ :=
  if j ≤ 0 then some 0 else xs[(j - 1).toNat]?

private theorem lookup_eq_readTrace (xs : List ℤ) (j : ℤ) :
    threeTermHofstadterLookup true xs.toArray j = readTrace xs j := by
  by_cases hj : j ≤ 0
  · rw [threeTermHofstadterLookup_true_of_nonpos _ hj]
    simp [readTrace, hj]
  · rw [threeTermHofstadterLookup_of_pos _ _ (by omega), List.getElem?_toArray]
    simp [readTrace, hj]

private def prevTrace (xs : List ℤ) (i : ℕ) : ℤ := xs[xs.length - i]?.getD 0

private def stepTrace (xs : List ℤ) : Option ℤ :=
  let n : ℤ := xs.length + 1
  (readTrace xs (n - prevTrace xs 1)).bind fun a =>
  (readTrace xs (n - prevTrace xs 2)).bind fun b =>
  (readTrace xs (n - prevTrace xs 3)).map fun c => a + b + c

private theorem next_eq_stepTrace (xs : List ℤ) (hxs : 3 ≤ xs.length) :
    threeTermHofstadterNext true xs.toArray = stepTrace xs := by
  have prev (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
      threeTermHofstadterLookup true xs.toArray ((xs.toArray.size : ℤ) + 1 - i) =
        some (prevTrace xs i) := by
    rw [lookup_eq_readTrace, List.size_toArray]
    have hpos : ¬ ((xs.length : ℤ) + 1 - i ≤ 0) := by omega
    have hidx : ((xs.length : ℤ) + 1 - i - 1).toNat = xs.length - i := by omega
    simp only [readTrace, hpos, ite_false, hidx, prevTrace]
    rw [getElem?_pos xs _ (by omega), Option.getD_some]
  rw [threeTermHofstadterNext_eq _ _ (prev 1 (by decide) (by decide))
    (prev 2 (by decide) (by decide)) (prev 3 (by decide) (by decide))]
  simp only [lookup_eq_readTrace, List.size_toArray, stepTrace]

set_option maxRecDepth 2048 in
private theorem step_trace74 {d : ℕ} (hd : d < 76) :
    stepTrace (seed74 ++ trace74.take d) = some (trace74[d]?.getD 0) := by
  -- Only the numerical list computation is decided, with no ATLAS definition in it.
  interval_cases d <;> decide

example (r : Fin 7) :
    threeTermHofstadterTerm true ((List.range 74).map fun i : ℕ => (i : ℤ) + 1) (144 + r.val) =
      some ([72, 146, 148, 7, 213, 151, 72].getD r.val 0 : ℤ) := by
  have hseed : seed74.length = 74 := by simp [seed74]
  have htrace : trace74.length = 76 := rfl
  apply threeTermHofstadterTerm_of_invariant (P := fun xs => ∃ d ≤ 76, xs = tracePrefix74 d)
  · exact ⟨0, by decide, rfl⟩
  · rintro xs ⟨d, hd, rfl⟩ hx
    have hs := size_tracePrefix74 hd
    have hr := r.isLt
    have hlt : d < 76 := by omega
    refine ⟨trace74[d]?.getD 0, ?_, d + 1, by omega, ?_⟩
    · unfold tracePrefix74
      rw [next_eq_stepTrace _ (by simp [hseed]; omega), step_trace74 hlt]
    · have hbound : d < trace74.length := by omega
      simp only [tracePrefix74, getElem?_pos trace74 d hbound, Option.getD_some]
      rw [List.push_toArray, List.append_assoc, ← List.take_succ_eq_append_getElem hbound]
  · rintro xs ⟨d, hd, rfl⟩ hx
    have hs := size_tracePrefix74 hd
    have hr := r.isLt
    have hread : 70 + r.val ≤ d := by
      -- The extension is read at zero-based offset 69 + r.
      omega
    rw [tracePrefix74, lookup_eq_readTrace]
    have hpos : ¬ ((↑(144 + r.val) : ℤ) ≤ 0) := by omega
    have hidx : ((↑(144 + r.val) : ℤ) - 1).toNat = 74 + (69 + r.val) := by omega
    simp only [readTrace, hpos, ite_false, hidx]
    rw [List.getElem?_append_right (by simp [hseed]), hseed,
      Nat.add_sub_cancel_left, List.getElem?_take]
    simp only [show 69 + r.val < d by omega, ite_true]
    interval_cases (r.val) <;> decide

-- In this residue class N = 72 has the inclusive endpoint 2N - 2 = 142.
example : threeTermHofstadterTerm true ((List.range 72).map fun i : ℕ => (i : ℤ) + 1) 142 =
    some 72 :=
  threeTermHofstadter_padded_linear_period_seven (N := 72) (by decide) 10 0
    (by decide) (by decide) (by decide) (by decide)

-- For N = 74 the inclusive endpoint is instead 2N + 2 = 150, the last entry of a cycle.
example : threeTermHofstadterTerm true ((List.range 74).map fun i : ℕ => (i : ℤ) + 1) 150 =
    some 72 :=
  threeTermHofstadter_padded_linear_period_seven (N := 74) (by decide) 10 6
    (by decide) (by decide) (by decide) (by decide)

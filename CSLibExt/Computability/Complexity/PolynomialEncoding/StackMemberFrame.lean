/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackCountMatches
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun
import Mathlib.Tactic.FinCases

/-!
# Testing whether a word occurs in a framed table

A copied scan tests equality against each complete payload. The original table and query are
unchanged. The proof charges the full bit length of the copy and all comparison work and
clears the unary match count before returning the Boolean result.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The equality scan uses the initial seven registers. -/
def memberFrameLayout (l : Fin 9 ↪ K) : Fin 7 ↪ K := (Fin.castLEEmb (by decide : 7 ≤ 9)).trans l

/-- The query is at 4, the read-only table at 7, and the temporary table copy at 0. -/
noncomputable def memberFramedWord (l : Fin 9 ↪ K) : Program K Bool :=
  bind (copy (l 7) (l 0) (l 8)) fun _ =>
    bind (countFramedMatches (memberFrameLayout l)) fun _ =>
      bind (empty (l 3)) fun miss => bind (clear (l 3)) (fun _ => pure (!miss))

/-- The scan reports exact word membership and restores the entire store. -/
theorem memberFramedWord_run (l : Fin 9 ↪ K) (S : Store K) (rows : List (List Bool))
    (q : List Bool) (N : ℕ) (h₄ : S (l 4) = q) (h₇ : S (l 7) = rows.flatMap delimit)
    (hN : (S (l 7)).length ≤ N) (he : ∀ i : Fin 9, i ≠ 4 → i ≠ 7 → S (l i) = []) :
    Works (memberFramedWord l) ((N + 1) * (5 * N + 12) + 3 * N + 5) S
      (some (decide (q ∈ rows), S)) := by
  let p := memberFrameLayout l
  let T := update S (l 0) (S (l 7))
  have ne {i j : Fin 9} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := copy_run (l 7) (l 0) (l 8) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S (he 8 (by decide) (by decide))
  rw [he 0 (by decide) (by decide), List.append_nil] at hCopy
  have ht (j : Fin 9) (hj : j ≠ 0) : T (l j) = S (l j) := update_of_ne (ne hj) _ _
  have ht₀ : T (p 0) = rows.flatMap delimit := (update_self _ _ _).trans h₇
  have htN : (T (p 0)).length ≤ N := by rw [ht₀, ← h₇]; exact hN
  have hWork (i : Fin 9) (h₀ : i ≠ 0) (h₄' : i ≠ 4) (h₇' : i ≠ 7) : T (l i) = [] :=
    (ht _ h₀).trans (he i h₄' h₇')
  obtain ⟨U, hCount, hu₀, hu₁, hu₂, hu₃, _, _, _, huFrame⟩ :=
    countFramedMatches_run p rows q T N ht₀ htN (hWork 1 (by decide) (by decide) (by decide))
      (hWork 2 (by decide) (by decide) (by decide)) (hWork 3 (by decide) (by decide) (by decide))
      ((ht 4 (by decide)).trans h₄) (hWork 5 (by decide) (by decide) (by decide))
      (hWork 6 (by decide) (by decide) (by decide))
  have hRestore : update U (l 3) [] = S := by
    funext k
    by_cases h0 : k = l 0
    · subst k; rw [update_of_ne (ne (by decide)), he 0 (by decide) (by decide)]
      exact hu₀
    by_cases h1 : k = l 1
    · subst k; rw [update_of_ne (ne (by decide)), he 1 (by decide) (by decide)]
      exact hu₁
    by_cases h2 : k = l 2
    · subst k; rw [update_of_ne (ne (by decide)), he 2 (by decide) (by decide)]
      exact hu₂
    by_cases h3 : k = l 3
    · subst k; rw [update_self, he 3 (by decide) (by decide)]
    have hOut : k ∉ Set.range (matchFrameLayout p) := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact h0 hi.symm
      · exact h1 hi.symm
      · exact h2 hi.symm
      · exact h3 hi.symm
    exact (update_of_ne h3 _ _).trans ((huFrame _ hOut).trans (update_of_ne h0 _ _))
  have hum : U (l 3) = cnt true (numWordMatches q rows) := hu₃
  have hCheck := empty_run (l 3) U
  rw [hum] at hCheck
  have hBool : (!(cnt true (numWordMatches q rows)).isEmpty) = decide (q ∈ rows) := by
    by_cases hq : q ∈ rows
    · have hp : q ∈ rows.filter (fun w => decide (w = q)) := List.mem_filter.mpr ⟨hq, by simp⟩
      have hpos : 0 < numWordMatches q rows := List.length_pos_of_mem hp
      cases h : numWordMatches q rows with
      | zero => omega
      | succ k => simp [hq, cnt]
    · have hZero : numWordMatches q rows = 0 := by
        unfold numWordMatches
        have h : rows.filter (fun w => decide (w = q)) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro r hr
          obtain ⟨hm, hp⟩ := List.mem_filter.mp hr
          exact hq ((of_decide_eq_true hp) ▸ hm)
        rw [h, List.length_nil]
      simp [hq, hZero, cnt]
  have hClear := clear_run (l 3) U
  rw [hum] at hClear
  simp only [cnt, List.length_replicate] at hClear
  rw [hRestore] at hClear
  let next (miss : Bool) : Program K Bool := bind (clear (l 3)) (fun _ => pure (!miss))
  have hNext : Works (next (cnt true (numWordMatches q rows)).isEmpty)
      (numWordMatches q rows + 2) U (some (decide (q ∈ rows), S)) := by
    have hp : Works (pure (!(cnt true (numWordMatches q rows)).isEmpty)) 1 S
        (some (decide (q ∈ rows), S)) := by
      rw [hBool]
      exact pure_run _ S
    have h := bind_some (q := fun _ => pure (!(cnt true (numWordMatches q rows)).isEmpty)) hClear hp
    exact h.mono (by omega)
  have hSuffix := bind_some (q := fun _ => bind (empty (l 3)) next) hCount
    (bind_some (q := next) hCheck hNext)
  have hRun := bind_some (q := fun _ => bind (countFramedMatches p) fun _ =>
    bind (empty (l 3)) next) hCopy hSuffix
  have hRows : rows.length ≤ N := (frameCount_le rows).trans (h₇ ▸ hN)
  have hMatches : numWordMatches q rows ≤ rows.length := List.length_filter_le _ _
  have hScan := Nat.mul_le_mul_right (5 * N + 12) (Nat.add_le_add_right hRows 1)
  exact hRun.mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords

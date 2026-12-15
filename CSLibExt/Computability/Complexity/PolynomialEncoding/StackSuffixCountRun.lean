/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupFrames
public import Mathlib.Tactic.FinCases

/-!
# Counting a name in a copy of the unread suffix

The last-occurrence scan leaves its input suffix alone. Count matches in a separate copy and
return only the unary count. The exact frame property here makes the work space reusable at
each subsequent lookup.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The suffix-count phase only writes its result counter. Both source and query are preserved,
and the bound is in the actual encoded suffix length and number of framed words. -/
theorem dedupSuffixCount_run (l : Fin 11 ↪ K) (S : Store K) (rows : List (List Bool))
    (q : List Bool) (N : ℕ) (hs : S (l 0) = rows.flatMap delimit) (hN : (S (l 0)).length ≤ N)
    (hq : S (l 1) = q) (he : ∀ i : Fin 11, 4 ≤ i.val → S (l i) = []) :
    Works (bind (copy (l 0) (l 4) (l 10)) (fun _ => countFramedMatches (suffixCountLayout l)))
      (2 * N + 2 + (rows.length + 1) * (5 * N + 12)) S
      (some ((), update S (l 7) (cnt true (numWordMatches q rows)))) := by
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  let A := update S (l 4) (S (l 0))
  let p := suffixCountLayout l
  have hCopy : Works (copy (l 0) (l 4) (l 10)) (2 * (S (l 0)).length + 2) S (some ((), A)) := by
    have h := copy_run (l 0) (l 4) (l 10) (ne (by decide)) (ne (by decide))
      (ne (by decide)) S (he 10 (by decide))
    simpa only [he 4 (by decide), List.append_nil] using h
  have h₀ : A (p 0) = rows.flatMap delimit := by
    change update S (l 4) (S (l 0)) (l 4) = _
    rw [update_self, hs]
  have hAN : (A (p 0)).length ≤ N := by rwa [h₀, ← hs]
  have h₁ : A (p 1) = [] := by
    change A (l 5) = []
    simp [A, ne (show (5 : Fin 11) ≠ 4 by decide), he 5 (by decide)]
  have h₂ : A (p 2) = [] := by
    change A (l 6) = []
    simp [A, ne (show (6 : Fin 11) ≠ 4 by decide), he 6 (by decide)]
  have h₃ : A (p 3) = [] := by
    change A (l 7) = []
    simp [A, ne (show (7 : Fin 11) ≠ 4 by decide), he 7 (by decide)]
  have h₄ : A (p 4) = q := by
    change A (l 1) = q
    simp [A, ne (show (1 : Fin 11) ≠ 4 by decide), hq]
  have h₅ : A (p 5) = [] := by
    change A (l 8) = []
    simp [A, ne (show (8 : Fin 11) ≠ 4 by decide), he 8 (by decide)]
  have h₆ : A (p 6) = [] := by
    change A (l 9) = []
    simp [A, ne (show (9 : Fin 11) ≠ 4 by decide), he 9 (by decide)]
  obtain ⟨T, hCount, ht₀, ht₁, ht₂, ht₃, -, -, -, hframe⟩ :=
    countFramedMatches_run p rows q A N h₀ hAN h₁ h₂ h₃ h₄ h₅ h₆
  have hT : T = update S (l 7) (cnt true (numWordMatches q rows)) := by
    funext k
    by_cases hk : k = l 7
    · subst k
      rw [update_self]
      exact ht₃
    rw [update_of_ne hk]
    by_cases ho : k ∈ Set.range (matchFrameLayout p)
    · obtain ⟨j, rfl⟩ := ho
      fin_cases j
      · exact ht₀.trans (he 4 (by decide)).symm
      · exact ht₁.trans (he 5 (by decide)).symm
      · exact ht₂.trans (he 6 (by decide)).symm
      · exact (hk rfl).elim
    · have hne : k ≠ l 4 := fun h => ho ⟨0, h.symm⟩
      exact (hframe k ho).trans (update_of_ne hne _ _)
  rw [hT] at hCount
  refine (bind_some (q := fun _ => countFramedMatches p) hCopy hCount).mono ?_
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hN) 2) _

end Cslib.Complexity.PolynomialEncoding.StackWords

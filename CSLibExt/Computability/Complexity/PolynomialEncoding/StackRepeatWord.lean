/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop

/-!
# Repeating a fixed read-only block on a unary count

After constructing one switch block, copy its exact forward word once per wire.
The word itself is never consumed. The loop bound includes every bit copied on every iteration.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Copy the word in slot 0 to the head of slot 4, once for every mark in slot 1. -/
def repeatWord (l : Fin 5 ↪ K) : Program K Unit := forUnary (l 1) (l 2) (copy (l 0) (l 4) (l 3))

/-- The repeat output is the exact canonical concatenation of the requested copies. -/
theorem repeatWord_run (l : Fin 5 ↪ K) (S : Store K) (word : List Bool) (n : ℕ)
    (hw : S (l 0) = word) (hn : S (l 1) = cnt true n) (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) :
    Works (repeatWord l) (n * (2 * word.length + 3) + n + 2) S
      (some ((), update S (l 4) ((List.replicate n word).flatten ++ S (l 4)))) := by
  have ne {j k : Fin 5} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  let pref (i : ℕ) := (List.replicate i word).flatten ++ S (l 4)
  let P (i : ℕ) (T : Store K) :=
    ∀ k, k ≠ l 1 → k ≠ l 2 → T k = update S (l 4) (pref i) k
  have hP (i : ℕ) (A T : Store K) (h : ∀ k, k ≠ l 1 → k ≠ l 2 → T k = A k) :
      P i A → P i T := fun ha k h₁ h₂ => (h k h₁ h₂).trans (ha k h₁ h₂)
  have hBody (i : ℕ) (_ : i < n) (T : Store K) (_ : T (l 1) = cnt true (n - 1 - i))
      (_ : T (l 2) = cnt true (i + 1)) (hT : P i T) :
      ∃ U, Works (copy (l 0) (l 4) (l 3)) (2 * word.length + 2) T (some ((), U)) ∧
        U (l 1) = T (l 1) ∧ U (l 2) = T (l 2) ∧ P (i + 1) U := by
    have ht₀ : T (l 0) = word := by
      rw [hT _ (ne (by decide)) (ne (by decide)), update_of_ne (ne (by decide)), hw]
    have ht₃ : T (l 3) = [] := by
      rw [hT _ (ne (by decide)) (ne (by decide)), update_of_ne (ne (by decide)), h₃]
    have ht₄ : T (l 4) = pref i :=
      (hT _ (ne (by decide)) (ne (by decide))).trans (update_self _ _ _)
    let U := update T (l 4) (pref (i + 1))
    have he : word ++ pref i = pref (i + 1) := by
      simp only [pref, List.replicate_succ, List.flatten_cons, List.append_assoc]
    have hc := copy_run (l 0) (l 4) (l 3) (ne (by decide)) (ne (by decide)) (ne (by decide)) T ht₃
    rw [ht₀, ht₄, he] at hc
    refine ⟨U, hc, update_of_ne (ne (by decide)) _ _, update_of_ne (ne (by decide)) _ _, ?_⟩
    intro k hk₁ hk₂
    by_cases hk : k = l 4
    · subst k; simp [U]
    · rw [show U k = T k from update_of_ne hk _ _, update_of_ne hk]
      exact (hT k hk₁ hk₂).trans (update_of_ne hk _ _)
  have hInit : P 0 S := by
    intro k _ _
    change S k = update S (l 4) (S (l 4)) k
    rw [update_eq_self]
  have h := forUnary_run (l 1) (l 2) (ne (by decide)) (copy (l 0) (l 4) (l 3))
    n (2 * word.length + 2) P hP hBody S hn h₂ hInit
  refine h.weaken le_rfl (fun r T h => ?_)
  obtain ⟨rfl, ht₁, ht₂, ht⟩ := h
  apply congrArg (fun X : Store K => some ((), X))
  funext k
  by_cases h₁ : k = l 1
  · subst k; rw [ht₁, update_of_ne (ne (by decide)), hn]
  by_cases h₂' : k = l 2
  · subst k; rw [ht₂, update_of_ne (ne (by decide)), h₂]
  exact ht k h₁ h₂'

end Cslib.Complexity.PolynomialEncoding.StackWords

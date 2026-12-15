/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop

/-!
# Saturating subtraction of generated counts

A subtraction scans one unary count and drops one mark per visit from the destination. The
subtrahend and the work register are restored. Testing the remainder for emptiness can compare
bounded indices without any arithmetic on the original binary variable names.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Drop one mark if present. -/
noncomputable def decrementUnary (k : K) : Program K Unit :=
  bind (pop k) (fun _ => pure ())

/-- Decrement is saturated at zero; adjacent cells and other stacks are unchanged. -/
theorem decrementUnary_run (k : K) (S : Store K) (n : ℕ) (h : S k = cnt true n) :
    Works (decrementUnary k) 2 S (some ((), update S k (cnt true (n - 1)))) := by
  let T := update S k (S k).tail
  have ht := pop_run k S
  have h' := bind_some (q := fun _ => pure ()) ht (pure_run () T)
  have hTail : (S k).tail = cnt true (n - 1) := by
    rw [h]
    cases n <;> rfl
  change Works (decrementUnary k) 2 S (some ((), update S k (S k).tail)) at h'
  rw [hTail] at h'
  exact h'

/-- Subtract the count in slot 0 from slot 2, saturating at zero. Slot 1 is the loop scratch. -/
noncomputable def subtractUnary (l : Fin 3 ↪ K) : Program K Unit :=
  forUnary (l 0) (l 1) (decrementUnary (l 2))

/-- Subtraction takes linearly many machine steps in the size of the subtrahend, and only the
result register changes. Its unary size never exceeds the original result register's size. -/
theorem subtractUnary_run (l : Fin 3 ↪ K) (S : Store K) (n m : ℕ)
    (h₀ : S (l 0) = cnt true n) (h₁ : S (l 1) = []) (h₂ : S (l 2) = cnt true m) :
    Works (subtractUnary l) (4 * n + 2) S
      (some ((), update S (l 2) (cnt true (m - n)))) := by
  have ne {i j : Fin 3} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  let P (i : ℕ) (T : Store K) :=
    ∀ k, k ≠ l 0 → k ≠ l 1 → T k = update S (l 2) (cnt true (m - i)) k
  have hold (i : ℕ) (A T : Store K) (h : ∀ k, k ≠ l 0 → k ≠ l 1 → T k = A k) :
      P i A → P i T := fun ha k h0 h1 => (h k h0 h1).trans (ha k h0 h1)
  have hBody (i : ℕ) (_ : i < n) (A : Store K) (_ : A (l 0) = cnt true (n - 1 - i))
      (_ : A (l 1) = cnt true (i + 1)) (hA : P i A) :
      ∃ T, Works (decrementUnary (l 2)) 2 A (some ((), T)) ∧
        T (l 0) = A (l 0) ∧ T (l 1) = A (l 1) ∧ P (i + 1) T := by
    have ha : A (l 2) = cnt true (m - i) := by
      rw [hA _ (ne (by decide)) (ne (by decide)), update_self]
    let T := update A (l 2) (cnt true (m - (i + 1)))
    have ht := decrementUnary_run (l 2) A (m - i) ha
    rw [Nat.sub_sub] at ht
    refine ⟨T, ht, update_of_ne (ne (by decide)) _ _, update_of_ne (ne (by decide)) _ _, ?_⟩
    intro k h0 h1
    by_cases hk : k = l 2
    · subst k
      simp [T]
    · simp only [T, update_of_ne hk]
      exact (hA k h0 h1).trans (update_of_ne hk _ _)
  have hInit : P 0 S := by
    intro k _ _
    rw [Nat.sub_zero, ← h₂, update_eq_self]
  have hr := forUnary_run (l 0) (l 1) (ne (by decide)) (decrementUnary (l 2))
    n 2 P hold hBody S h₀ h₁ hInit
  refine hr.weaken (by omega) (fun o T h => ?_)
  obtain ⟨rfl, ht₀, ht₁, hT⟩ := h
  apply congrArg (fun U : Store K => some ((), U))
  funext k
  by_cases hk₀ : k = l 0
  · subst k
    rw [ht₀, update_of_ne (ne (by decide)), h₀]
  by_cases hk₁ : k = l 1
  · subst k
    rw [ht₁, update_of_ne (ne (by decide)), h₁]
  exact hT k hk₀ hk₁

end Cslib.Complexity.PolynomialEncoding.StackWords

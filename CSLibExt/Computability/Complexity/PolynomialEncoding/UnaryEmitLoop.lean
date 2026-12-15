/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop

/-!
# Collecting output from a unary-bounded traversal

Each iteration appends its bit fragment to the forward output by pushing the reversed
fragment onto the same accumulator. The loop bound charges every body, while the proof of
its final store preserves the two unary counters and all read-only input registers.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- The output of a bounded traversal in increasing order, before reversing its old accumulator. -/
def unaryLoopWord (fragment : ℕ → List Bool) (n : ℕ) : List Bool :=
  (List.range n).flatMap fragment

/-- Extend the forward output prefix by the next iteration's fragment. -/
theorem unaryLoopWord_succ (fragment : ℕ → List Bool) (n : ℕ) :
    unaryLoopWord fragment (n + 1) = unaryLoopWord fragment n ++ fragment n := by
  simp only [unaryLoopWord, List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- If each iteration changes only the accumulator's output, the complete traversal emits the
canonical concatenation of its fragments. The body bound is charged once for every count mark. -/
theorem forUnary_emit_run (counter done out : K) (hc : counter ≠ done)
    (hco : counter ≠ out) (hdo : done ≠ out) (body : Program K Unit)
    (n B : ℕ) (S : Store K) (hcount : S counter = cnt true n) (hdone : S done = [])
    (fragment : ℕ → List Bool)
    (hBody : ∀ i < n, ∀ T : Store K, T counter = cnt true (n - 1 - i) →
      T done = cnt true (i + 1) → (∀ k, k ≠ counter → k ≠ done → k ≠ out → T k = S k) →
      Works body B T (some ((), update T out ((fragment i).reverse ++ T out)))) :
    Works (forUnary counter done body) (n * (B + 1) + n + 2) S
      (some ((), update S out ((unaryLoopWord fragment n).reverse ++ S out))) := by
  let P (i : ℕ) (T : Store K) :=
    ∀ k, k ≠ counter → k ≠ done →
      T k = update S out ((unaryLoopWord fragment i).reverse ++ S out) k
  have hp (i : ℕ) (A T : Store K) (h : ∀ k, k ≠ counter → k ≠ done → T k = A k) :
      P i A → P i T := fun hA k h₀ h₁ => (h k h₀ h₁).trans (hA k h₀ h₁)
  have hStep (i : ℕ) (hi : i < n) (T : Store K) (h₀ : T counter = cnt true (n - 1 - i))
      (h₁ : T done = cnt true (i + 1)) (hT : P i T) :
      ∃ U, Works body B T (some ((), U)) ∧ U counter = T counter ∧ U done = T done ∧
        P (i + 1) U := by
    let U := update T out ((fragment i).reverse ++ T out)
    have hOther (k : K) (hk₀ : k ≠ counter) (hk₁ : k ≠ done) (hko : k ≠ out) : T k = S k :=
      (hT k hk₀ hk₁).trans (update_of_ne hko _ _)
    have hOut : T out = (unaryLoopWord fragment i).reverse ++ S out :=
      (hT out hco.symm hdo.symm).trans (update_self _ _ _)
    refine ⟨U, hBody i hi T h₀ h₁ hOther, update_of_ne hco _ _, update_of_ne hdo _ _, ?_⟩
    intro k hk₀ hk₁
    by_cases hko : k = out
    · subst k
      simp only [U, update_self, hOut, unaryLoopWord_succ, List.reverse_append, List.append_assoc]
    · change update T out _ k = update S out _ k
      rw [update_of_ne hko, update_of_ne hko]
      exact hOther k hk₀ hk₁ hko
  have hInit : P 0 S := by
    intro k _ _
    change S k = update S out (S out) k
    rw [update_eq_self]
  have h := forUnary_run counter done hc body n B P hp hStep S hcount hdone hInit
  refine h.weaken le_rfl (fun r T hT => ?_)
  obtain ⟨rfl, h₀, h₁, hT⟩ := hT
  apply congrArg (fun U : Store K => some ((), U))
  funext k
  by_cases hk₀ : k = counter
  · subst k; rw [h₀, update_of_ne hco, hcount]
  by_cases hk₁ : k = done
  · subst k; rw [h₁, update_of_ne hdo, hdone]
  exact hT k hk₀ hk₁

end Cslib.Complexity.PolynomialEncoding.StackWords

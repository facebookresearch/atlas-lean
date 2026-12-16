/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Selecting from intervals with a budget for upward variation

The positive gap between successive intervals is a lower bound on the rise of any
selection. To realize all chain budgets at once, first accumulate the worst gap sums
ending at each point. Subtracting a second monotone function puts these accumulated
values inside the intervals without increasing their upward variation.
-/

public section

namespace MathlibExt.Analysis.Approximation

open Finset

/-- Let `L, U` be real bounds indexed by a preorder. A single selection between the bounds
can have sum of positive increments at most `B x` on every finite nondecreasing chain
ending at `x` if and only if every such chain has sum of positive gaps at most `B x`.
The gap for a step `s ≤ t` is `max 0 (L t - U s)`. Chains may repeat points and may have
zero steps. No ordering of the bounds is assumed, and the endpoint budget `B` need not be
monotone or uniformly bounded. -/
theorem exists_selection_positive_variation_iff {X : Type*} [Preorder X]
    (L U B : X → ℝ) :
    (∃ f : X → ℝ, (∀ x, L x ≤ f x ∧ f x ≤ U x) ∧
      ∀ (n : ℕ) (p : ℕ → X), (∀ k < n, p k ≤ p (k + 1)) →
        ∑ k ∈ range n, max 0 (f (p (k + 1)) - f (p k)) ≤ B (p n)) ↔
    ∀ (n : ℕ) (p : ℕ → X), (∀ k < n, p k ≤ p (k + 1)) →
      ∑ k ∈ range n, max 0 (L (p (k + 1)) - U (p k)) ≤ B (p n) := by
  constructor
  · rintro ⟨f, hf, hB⟩ n p hp
    refine le_trans (sum_le_sum ?_) (hB n p hp)
    intro k _
    exact max_le_max le_rfl (sub_le_sub (hf _).1 (hf _).2)
  · intro h
    let gap (x y : X) := max 0 (L y - U x)
    let S (x : X) := {s : ℝ | ∃ (n : ℕ) (p : ℕ → X), p n = x ∧
      (∀ k < n, p k ≤ p (k + 1)) ∧ s = ∑ k ∈ range n, gap (p k) (p (k + 1))}
    have seed (x : X) : (0 : ℝ) ∈ S x := ⟨0, fun _ => x, rfl, by simp, by simp⟩
    have bound (x : X) : B x ∈ upperBounds (S x) := by
      rintro _ ⟨n, p, rfl, hp, rfl⟩
      exact h n p hp
    let P (x : X) := sSup (S x)
    have step {x y : X} (hxy : x ≤ y) : gap x y ≤ P y - P x := by
      suffices P x ≤ P y - gap x y by linarith
      apply csSup_le ⟨_, seed x⟩
      rintro _ ⟨n, p, hn, hp, rfl⟩
      apply le_sub_iff_add_le.mpr
      apply le_csSup ⟨_, bound y⟩
      let q (k : ℕ) := if k ≤ n then p k else y
      refine ⟨n + 1, q, by simp [q], ?_, ?_⟩
      · intro k hk
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
        · simpa [q, hkn.le, Nat.succ_le_of_lt hkn] using hp k hkn
        · simpa [q, hn] using hxy
      · rw [sum_range_succ]
        apply congrArg₂ (· + ·)
        · apply sum_congr rfl
          intro k hk
          have hkn := mem_range.mp hk
          simp [q, hkn.le, Nat.succ_le_of_lt hkn]
        · simp [q, hn]
    let A (x : X) := {a : ℝ | ∃ z ≤ x, a = P z - U z}
    have self (x : X) : P x - U x ∈ A x := ⟨x, le_rfl, rfl⟩
    have upper (x : X) : P x - L x ∈ upperBounds (A x) := by
      rintro _ ⟨z, hz, rfl⟩
      have hgap : L x - U z ≤ P x - P z := (le_max_right _ _).trans (step hz)
      linarith
    let Q (x : X) := sSup (A x)
    have hQ : Monotone Q := by
      intro x y hxy
      apply csSup_le ⟨_, self x⟩
      rintro _ ⟨z, hz, rfl⟩
      exact le_csSup ⟨_, upper y⟩ ⟨z, hz.trans hxy, rfl⟩
    refine ⟨fun x => P x - Q x, ?_, ?_⟩
    · intro x
      have lo : P x - U x ≤ Q x := le_csSup ⟨_, upper x⟩ (self x)
      have hi : Q x ≤ P x - L x := csSup_le ⟨_, self x⟩ (upper x)
      constructor <;> linarith
    · intro n p hp
      calc
        _ ≤ ∑ k ∈ range n, (P (p (k + 1)) - P (p k)) := by
          apply sum_le_sum
          intro k hk
          have hle := hp k (mem_range.mp hk)
          apply max_le ((le_max_left _ _).trans (step hle))
          linarith [hQ hle]
        _ = P (p n) - P (p 0) := sum_range_sub (fun k => P (p k)) n
        _ ≤ B (p n) := sub_le_self _ (le_csSup ⟨_, bound _⟩ (seed _)) |>.trans
          (csSup_le ⟨_, seed _⟩ (bound _))

end MathlibExt.Analysis.Approximation

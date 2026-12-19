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
# Additive approximation by alternating cycle inequalities

Each column gives a lower bound on the change in the row potential. Sum these bounds
along paths from a fixed row. Closing a path by just one more step gives a finite upper
bound for all its possible weights, even when the two index types are infinite.
-/

public section

namespace MathlibExt.Analysis.Approximation

open Finset

/-- Real bounds `L, U` on a product admit an intervening sum of a row function and a
column function if and only if every finite closed row walk has nonpositive weight.
Each step uses an arbitrary column and contributes the lower bound at its destination
minus the upper bound at its origin, both in that column. Repetitions are allowed. -/
theorem exists_additive_sandwich_iff_cycles {I J : Type*} (L U : I → J → ℝ) :
    (∃ (u : I → ℝ) (v : J → ℝ), ∀ i j, L i j ≤ u i + v j ∧ u i + v j ≤ U i j) ↔
    ∀ (n : ℕ) (p : ℕ → I) (q : ℕ → J), p n = p 0 →
      ∑ k ∈ range n, (L (p (k + 1)) (q k) - U (p k) (q k)) ≤ 0 := by
  constructor
  · rintro ⟨u, v, h⟩ n p q hp
    calc
      _ ≤ ∑ k ∈ range n, (u (p (k + 1)) - u (p k)) := by
        apply sum_le_sum
        intro k _
        linarith [(h (p (k + 1)) (q k)).1, (h (p k) (q k)).2]
      _ = 0 := by rw [sum_range_sub (fun k => u (p k)), hp, sub_self]
  · intro cycle
    rcases isEmpty_or_nonempty I with hi | hi
    · exact ⟨fun _ => 0, fun _ => 0, fun i => isEmptyElim i⟩
    rcases isEmpty_or_nonempty J with hj | hj
    · exact ⟨fun _ => 0, fun _ => 0, fun _ j => isEmptyElim j⟩
    obtain ⟨a⟩ := hi
    obtain ⟨b⟩ := hj
    let S (i : I) := {t : ℝ | ∃ (n : ℕ) (p : ℕ → I) (q : ℕ → J),
      p 0 = a ∧ p n = i ∧ t = ∑ k ∈ range n, (L (p (k + 1)) (q k) - U (p k) (q k))}
    have step {i : I} {t : ℝ} (ht : t ∈ S i) (z : I) (j : J) :
        t + (L z j - U i j) ∈ S z := by
      obtain ⟨n, p, q, h0, hn, rfl⟩ := ht
      let r (k : ℕ) := if k ≤ n then p k else z
      let s (k : ℕ) := if k < n then q k else j
      refine ⟨n + 1, r, s, by simp [r, h0], by simp [r], ?_⟩
      rw [sum_range_succ]
      apply congrArg₂ (· + ·)
      · apply sum_congr rfl
        intro k hk
        have hkn := mem_range.mp hk
        simp [r, s, hkn, hkn.le, Nat.succ_le_of_lt hkn]
      · simp [r, s, hn]
    have seed : (0 : ℝ) ∈ S a := ⟨0, fun _ => a, fun _ => b, rfl, rfl, by simp⟩
    have nonempty (i : I) : (S i).Nonempty := ⟨_, step seed i b⟩
    have bounded (i : I) : BddAbove (S i) := by
      refine ⟨U i b - L a b, ?_⟩
      intro t ht
      obtain ⟨n, p, q, h0, hn, heq⟩ := step ht a b
      linarith [cycle n p q (hn.trans h0.symm)]
    let u (i : I) := sSup (S i)
    have pair (i z : I) (j : J) : L z j - u z ≤ U i j - u i := by
      have hu : u i ≤ u z - (L z j - U i j) := by
        apply csSup_le (nonempty i)
        intro t ht
        exact le_sub_iff_add_le.mpr (le_csSup (bounded z) (step ht z j))
      linarith
    let V (j : J) := Set.range fun z => L z j - u z
    refine ⟨u, fun j => sSup (V j), ?_⟩
    intro i j
    have upper : U i j - u i ∈ upperBounds (V j) := by
      rintro _ ⟨z, rfl⟩
      exact pair i z j
    have iz : L i j - u i ∈ V j := ⟨i, rfl⟩
    exact ⟨by linarith [le_csSup ⟨_, upper⟩ iz], by linarith [csSup_le ⟨_, iz⟩ upper]⟩

/-- A real function `F` on an arbitrary product is approximable by `u i + v j` with
pointwise absolute error at most `R` exactly when every closed row walk of length `n`,
with an independent column chosen for each step, has sum of increments at most `2 n R`.
The increments compare the two successive rows in the chosen column. -/
theorem exists_additive_approx_iff_cycles {I J : Type*} (F : I → J → ℝ) (R : ℝ) :
    (∃ (u : I → ℝ) (v : J → ℝ), ∀ i j, |F i j - (u i + v j)| ≤ R) ↔
    ∀ (n : ℕ) (p : ℕ → I) (q : ℕ → J), p n = p 0 →
      ∑ k ∈ range n, (F (p (k + 1)) (q k) - F (p k) (q k)) ≤ n * (2 * R) := by
  have interval (a b : ℝ) : |a - b| ≤ R ↔ a - R ≤ b ∧ b ≤ a + R := by
    rw [abs_le]
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  simp_rw [interval]
  rw [exists_additive_sandwich_iff_cycles (fun i j => F i j - R) (fun i j => F i j + R)]
  have shift (a b : ℝ) : a - R - (b + R) = a - b - 2 * R := by linarith
  simp_rw [shift, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_nonpos]

end MathlibExt.Analysis.Approximation

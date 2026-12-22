/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.IntervalFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Control

open MathlibExt.Analysis.Control Finset

private def pulse (D : ℝ) (i : ℕ) := if i = 0 then D else 0
private def L (n : ℕ) : ℝ := if n = 2 then 1 else -5
private def U (n : ℕ) : ℝ := if n = 3 then 0 else 5

-- At the first decision the lower deadline at two requires a nominal state at
-- least D. The upper deadline at three requires at most 2 - D. Equality works.
example (D : ℝ) (hd : 0 ≤ D) :
    (∃ F : ℕ → ℝ → ℝ, (∀ i y, y + (-1) ≤ F i y ∧ F i y ≤ y + 1) ∧
      ∀ w : ℕ → ℝ, (∀ i, -pulse D i ≤ w i ∧ w i ≤ pulse D i) →
        ∃ x : ℕ → ℝ, x 0 = 1 ∧ (∀ i, x (i + 1) = F i (x i) + w i) ∧
          ∀ i, L i ≤ x i ∧ x i ≤ U i) ↔ D ≤ 1 := by
  have hp (i : ℕ) : -pulse D i ≤ pulse D i := by unfold pulse; split <;> linarith
  rw [exists_interval_feedback_iff 1 (fun _ => -1) (fun _ => 1) (fun i => -pulse D i)
    (pulse D) L U (by intro i; norm_num) hp]
  let A (n : ℕ) := ∑ i ∈ range n, (-1 + pulse D i)
  let B (n : ℕ) := ∑ i ∈ range n, (1 + -pulse D i)
  have ha (n : ℕ) : A (n + 1) = D - ((n : ℝ) + 1) := by
    induction n with
    | zero => simp [A, pulse]; ring
    | succ n ih =>
      rw [show A (n + 1 + 1) = A (n + 1) + (-1 + pulse D (n + 1)) from sum_range_succ _ _, ih]
      simp [pulse]
      ring
  have hb (n : ℕ) : B n = -A n := by
    unfold A B
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have lower (n : ℕ) : L n ≤ (n : ℝ) - 1 := by
    unfold L
    split
    · next h => subst n; norm_num
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  have upper (n : ℕ) : 3 - (n : ℝ) ≤ U n := by
    unfold U
    split
    · next h => subst n; norm_num
    · linarith [Nat.cast_nonneg (α := ℝ) n]
  change ((∀ j, L j - B j ≤ 1 ∧ 1 ≤ U j - A j) ∧
    ∀ i j k : ℕ, i < j → i < k → L j - B j + B i + 1 ≤ U k - A k + A i + -1) ↔ D ≤ 1
  constructor
  · intro h
    have h23 := h.2 0 2 3 (by decide) (by decide)
    norm_num [A, B, L, U, pulse, sum_range_succ] at h23
    linarith
  · intro h
    constructor
    · rintro (_ | n)
      · norm_num [L, U, A, B]
      · rw [hb, ha]
        have hl := lower (n + 1)
        have hu := upper (n + 1)
        push_cast at hl hu
        constructor <;> linarith
    · rintro i (_ | j) (_ | k) hj hk <;> try omega
      rw [hb, hb, ha, ha]
      cases i with
      | zero =>
        rw [show A 0 = 0 by simp [A]]
        have hl := lower (j + 1)
        have hu := upper (k + 1)
        push_cast at hl hu
        linarith
      | succ i =>
        rw [ha]
        have hj' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
        have hk' : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
        unfold L U
        split <;> split
        · have hdiff : (j : ℝ) + 1 = k := by exact_mod_cast (show j + 1 = k by omega)
          linarith
        all_goals linarith

end MathlibExtTest.Analysis.Control

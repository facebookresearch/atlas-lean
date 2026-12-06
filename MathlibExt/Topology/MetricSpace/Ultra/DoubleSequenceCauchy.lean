/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Double sequences with small steps in ultrametric spaces

In a pseudometric space satisfying the ultrametric inequality, a double sequence `a k l` whose
horizontal, vertical and diagonal steps eventually have distance `< ε` (for every `ε > 0`) is
Cauchy on `ℕ × ℕ`: by the ultrametric inequality, a chain of small steps has small total distance.

## Main results

* `ultrametric_double_seq_cauchy`
-/

@[expose] public section

private lemma ultra_chain {X : Type*} [PseudoMetricSpace X]
    (ultra : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (f : ℕ → X) (N : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hf : ∀ n : ℕ, N < n → dist (f n) (f (n + 1)) < ε) :
    ∀ m n : ℕ, N < m → N < n → dist (f m) (f n) < ε := by
  suffices h : ∀ (m : ℕ) (k : ℕ), N < m → dist (f m) (f (m + k)) < ε by
    intro m n hm hn
    rcases le_or_gt m n with hmn | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact h m k hm
    · rw [dist_comm]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hmn)
      exact h n k hn
  intro m k hm
  induction k with
  | zero => simp only [add_zero, dist_self]; exact hε
  | succ k ih =>
    have hstep : dist (f (m + k)) (f (m + k + 1)) < ε := hf (m + k) (by omega)
    calc dist (f m) (f (m + (k + 1)))
        _ = dist (f m) (f (m + k + 1)) := by ring_nf
        _ ≤ max (dist (f m) (f (m + k))) (dist (f (m + k)) (f (m + k + 1))) := ultra _ _ _
        _ < ε := max_lt ih hstep

/-- If `dist x z ≤ max (dist x y) (dist y z)` and the one-step distances of `a` eventually drop
below every `ε > 0`, then for every `ε > 0`, `dist (a k l) (a s t) < ε` for all large
`k, l, s, t`. -/
theorem ultrametric_double_seq_cauchy {X : Type*} [PseudoMetricSpace X]
    (ultra : ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z))
    (a : ℕ → ℕ → X)
    (hqc : ∀ ε > 0, ∃ N : ℕ, ∀ k l : ℕ, N < k → N < l →
      dist (a k l) (a (k + 1) l) < ε ∧
      dist (a k l) (a k (l + 1)) < ε ∧
      dist (a k l) (a (k + 1) (l + 1)) < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k l s t : ℕ, N < k → N < l → N < s → N < t →
      dist (a k l) (a s t) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hqc ε hε
  refine ⟨N, fun k l s t hk hl hs ht => ?_⟩
  have h1 : dist (a k l) (a s l) < ε := by
    exact ultra_chain ultra (fun n => a n l) N ε hε
      (fun n hn => (hN n l hn hl).1) k s hk hs
  have h2 : dist (a s l) (a s t) < ε := by
    exact ultra_chain ultra (fun n => a s n) N ε hε
      (fun n hn => (hN s n hs hn).2.1) l t hl ht
  calc dist (a k l) (a s t)
      _ ≤ max (dist (a k l) (a s l)) (dist (a s l) (a s t)) := ultra _ _ _
      _ < ε := max_lt h1 h2

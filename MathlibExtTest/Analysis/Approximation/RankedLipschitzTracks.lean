/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.RankedLipschitzTracks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation
open scoped NNReal

private def site (i : Bool) : ℝ := if i then 1 else 0
private def value (i : Bool) : ℝ := if i then 2 else 0
private def release (i : Bool) : ℕ := if i then 0 else 1

-- Each site needs two tracks out of four, but rank zero is unavailable at the
-- lower observation. The two blocks must overlap or be in the wrong order.
example (K : ℝ≥0) :
    (∃ (f : Fin 4 → ℝ → ℝ) (s : Bool → ℕ), Monotone f ∧ (∀ k, LipschitzWith K (f k)) ∧
      ∀ i, release i ≤ s i ∧ s i + 2 ≤ 4 ∧ ∀ k : Fin 4, s i ≤ k.val → k.val < s i + 2 →
        f k (site i) ∈ Set.Icc (value i) (value i)) ↔ 2 ≤ (K : ℝ) := by
  rw [exists_ranked_lipschitz_tracks_iff K 4 site value value release (fun _ => 4)
    (fun _ => 2) (by simp) (fun _ => le_rfl)]
  constructor
  · intro h
    by_contra! hlt
    have bad := h (fun n => if n = 0 then false else true) 1 (by
      intro k hk
      have he : k = 0 := by omega
      subst k
      simpa [value, site, Real.dist_eq] using hlt)
    norm_num [release] at bad
  · intro h p n hp
    cases n with
    | zero => cases he : p 0 <;> norm_num [release, he]
    | succ n =>
      have bad := hp 0 (Nat.zero_lt_succ n)
      cases he : p 0 <;> cases he' : p 1 <;>
        norm_num [he, he', value, site, Real.dist_eq] at bad <;> linarith [K.coe_nonneg]

-- An infinite, unbounded set of observations: all tracks must take the value
-- x at x. Equality in the distance allowance creates no strict separation.
example : ∃ (f : Fin 3 → ℝ → ℝ) (s : ℝ → ℕ), Monotone f ∧ (∀ k, LipschitzWith 1 (f k)) ∧
    ∀ i, 0 ≤ s i ∧ s i + 3 ≤ 3 ∧ ∀ k : Fin 3, s i ≤ k.val → k.val < s i + 3 →
      f k i ∈ Set.Icc i i := by
  refine (exists_ranked_lipschitz_tracks_iff 1 3 (fun i : ℝ => i) (fun i => i) (fun i => i)
    (fun _ => 0) (fun _ => 3) (fun _ => 3) (by simp) (fun _ => le_rfl)).mpr ?_
  intro p n h
  cases n with
  | zero => simp
  | succ n =>
    have ht := h 0 (Nat.zero_lt_succ n)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at ht
    linarith [neg_le_abs (p 0 - p 1)]

end MathlibExtTest.Analysis.Approximation

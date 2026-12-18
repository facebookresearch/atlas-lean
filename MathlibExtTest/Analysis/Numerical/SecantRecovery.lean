/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.SecantRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Numerical

open MathlibExt.Analysis.Numerical Finset

-- Exact observations recover the increment without any curvature information.
example (K : ℕ → ℝ) : RecoversIncrement (fun _ => 0) K 0 (fun y => y 1 - y 0) := by
  intro x y _ h
  have e (i : ℕ) : x i = y i := sub_eq_zero.mp (abs_nonpos_iff.mp (h i))
  simp [e]

-- For affine signals with error budget i + 1 the optimal radius is positive,
-- and no input-dependent finite prefix attains it.
private def noise (i : ℕ) : ℝ := (i : ℝ) + 1

example : (∃ F, RecoversIncrement noise (fun _ => 0) 1 F) ∧
    ¬ ∃ F, RecoversIncrement noise (fun _ => 0) 1 F ∧ ∀ y, ∃ N : ℕ, ∀ z : ℕ → ℝ,
      (∀ i ≤ N, z i = y i) → F z = F y := by
  have hb : 0 ≤ noise 0 := by norm_num [noise]
  have hm : Monotone noise := by
    intro i j h
    exact add_le_add_left (Nat.cast_le.mpr h) 1
  let r := secantRadius noise (fun _ => 0)
  have form (n : ℕ) : r n = ((n : ℝ) + 1 + 2) / ((n : ℝ) + 1) := by
    simp [r, secantRadius, noise]
    congr 1
    ring
  have gt (n : ℕ) : 1 < r n := by
    rw [form, lt_div_iff₀ (by positivity)]
    linarith
  rw [exists_initial_difference_estimator_iff hb hm (fun _ => le_rfl),
    exists_finite_estimator_iff_secant hb hm (fun _ => le_rfl) 1 zero_le_one]
  refine ⟨?_, fun ⟨n, hn⟩ => (gt n).not_ge hn⟩
  let t := sInf (Set.range r)
  change t ≤ 1
  by_contra! ht
  have hp : 0 < t - 1 := sub_pos.mpr ht
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (t - 1))
  have hl : t ≤ r n := csInf_le ⟨1, by rintro _ ⟨k, rfl⟩; exact (gt k).le⟩ ⟨n, rfl⟩
  rw [form, le_div_iff₀ (by positivity)] at hl
  linarith only [hl, ht, (div_lt_iff₀ hp).mp hn]

-- A single possible kink after two increments makes the two-step secant optimal.
private def kink (i : ℕ) : ℝ := if i = 1 then 2 else 0

example (R : ℝ) : (∃ F, RecoversIncrement (fun _ => 1) kink R F) ↔ 1 ≤ R := by
  have hk (i : ℕ) : 0 ≤ kink i := by unfold kink; split <;> norm_num
  rw [exists_initial_difference_estimator_iff zero_le_one (fun _ _ _ => le_rfl) hk]
  have mass (n : ℕ) : ∑ i ∈ range (n + 2), kink i = 2 := by
    induction n with
    | zero => norm_num [sum_range_succ, kink]
    | succ n ih =>
      rw [sum_range_succ, ih, show kink (n + 2) = 0 from ite_eq_right (by omega), add_zero]
  have total (n : ℕ) : ∑ i ∈ range (n + 2), ∑ j ∈ range i, kink j = 2 * (n : ℝ) := by
    induction n with
    | zero => norm_num [sum_range_succ, kink]
    | succ n ih => rw [sum_range_succ, ih, mass, Nat.cast_succ]; ring
  let r := secantRadius (fun _ => 1) kink
  have bot : 1 ∈ lowerBounds (Set.range r) := by
    rintro _ ⟨(_ | n), rfl⟩
    · norm_num [r, secantRadius]
    · unfold r secantRadius
      rw [total, le_div_iff₀ (by positivity), Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have atOne : r 1 = 1 := by norm_num [r, secantRadius, sum_range_succ, kink]
  have he : sInf (Set.range r) = 1 := le_antisymm (csInf_le ⟨_, bot⟩ ⟨1, atOne⟩)
    (le_csInf (Set.range_nonempty _) bot)
  change sInf (Set.range r) ≤ R ↔ 1 ≤ R
  rw [he]

end MathlibExtTest.Analysis.Numerical

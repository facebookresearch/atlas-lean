/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AccessibleSetsDegreeGrowth
import Mathlib.Tactic.Linarith

/-! # Tests for the growth bound for the degree of accessibility -/

namespace MetaMathlibExt

private def gaps (n : ℕ) : ℕ := 4 ^ n + 3

-- A three-coloring by residues already rules out a monochromatic pair with these gaps:
-- every gap is 1 modulo 3.
example : ∃ c : ℕ+ → Fin 3, ¬ ∃ x : Fin 2 → ℕ+, c (x 0) = c (x 1) ∧
    IsDDiffSequence (Set.range gaps) (fun i => ((x i : ℕ) : ℤ)) := by
  refine ⟨fun a => ⟨(a : ℕ) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rintro ⟨x, hc, hx⟩
  obtain ⟨_, ⟨n, rfl⟩, hgap⟩ := (isDDiffSequence_iff _ _).1 hx 0 (by decide)
  change ((x 1 : ℕ) : ℤ) - ((x 0 : ℕ) : ℤ) = (gaps n : ℤ) at hgap
  have hmod : gaps n % 3 = 1 := by
    rw [gaps, Nat.add_mod, Nat.pow_mod]
    norm_num
  have heq := congrArg Fin.val hc
  change (x 0 : ℕ) % 3 = (x 1 : ℕ) % 3 at heq
  have hsum : (x 1 : ℕ) = (x 0 : ℕ) + gaps n := by omega
  rw [hsum, Nat.add_mod, hmod] at heq
  omega

-- The ratio-three bound fails at both prefix steps; the client example uses a later cutoff.
example : gaps 1 < 3 * gaps 0 ∧ gaps 2 < 3 * gaps 1 := by decide

example : ¬ IsRAccessible 3 (Set.range gaps) := by
  refine accessibility_degree_growth_bound 3 (Set.range gaps) gaps (by decide) ?_ rfl
    (by decide) (1 / 2) (by norm_num) 3 (by decide) ?_
  · apply strictMono_nat_of_lt_succ
    intro n
    have hpos : 0 < 4 ^ n := by positivity
    simp only [gaps, pow_succ]
    omega
  · intro n hn
    have hpow : (16 : ℝ) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast (show 4 ^ 2 ≤ 4 ^ n from Nat.pow_le_pow_right (by decide) (by omega))
    simp only [gaps, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
    norm_num
    linarith only [hpow]

end MetaMathlibExt

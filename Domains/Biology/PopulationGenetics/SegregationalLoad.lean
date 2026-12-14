/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segregational load at an overdominant equilibrium

With viabilities `1 - s`, `1`, `1 - t` and the overdominant equilibrium frequency
`p_e = t / (s + t)`, the mean viability under random mating is `1 - s t / (s + t)`, the load
`s t / (s + t)` is at most `1/2`, and inbreeding at coefficient `F` multiplies the load by `1 + F`
(`segregationalLoad`).

Source: J. Felsenstein, "Theoretical Evolutionary Genetics" (GENOME 562 course text, University
of Washington, version of December 2019), https://felsenst.github.io/pgbook/pgbook.pdf,
Section II.8, equation (II-119); Chapter II, Exercise 14; Section V.14, equation (V-48).
-/

@[expose] public section

namespace MathlibExt.Biology.PopulationGenetics.SegregationalLoad

/-- **Segregational load at an overdominant equilibrium.** Let the genotypes `AA`, `Aa`, `aa`
have viabilities `1 - s`, `1`, `1 - t` with `0 < s, t ≤ 1`, and let `p_e = t / (s + t)` be the
interior equilibrium frequency of `A` under random mating. Then:

1. the mean viability at `p_e` is
   `1 - s p_e² - t (1 - p_e)² = 1 - s t / (s + t)`, so the segregational load, the reduction
   relative to the fittest genotype `Aa`, is `s t / (s + t)`;
2. this load is half the harmonic mean `2 / (1/s + 1/t)` of `s` and `t`, and is at most `1/2`;
3. for genotype frequencies `p_e² + F p_e q_e`, `2 p_e q_e (1 - F)`, `q_e² + F p_e q_e` of
   inbreeding coefficient `F` (`q_e = 1 - p_e`), the mean viability is
   `1 - (1 + F) s t / (s + t)`; in particular complete inbreeding (`F = 1`) doubles the load.

Source: J. Felsenstein, "Theoretical Evolutionary Genetics" (GENOME 562 course text, University
of Washington, version of December 2019), https://felsenst.github.io/pgbook/pgbook.pdf,
Section II.8 "Selection and Fitness", subsection "Segregational load", equation (II-119);
Chapter II, Exercise 14 (the bound `1/2`); Section V.14, equation (V-48). -/
public theorem segregationalLoad (s t : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    (ht1 : t ≤ 1) :
    let pe := t / (s + t)
    (1 - s * pe ^ 2 - t * (1 - pe) ^ 2 = 1 - s * t / (s + t)) ∧
    s * t / (s + t) = (2 / (1 / s + 1 / t)) / 2 ∧ s * t / (s + t) ≤ 1 / 2 ∧
    ∀ F : ℝ, (pe ^ 2 + F * pe * (1 - pe)) * (1 - s) + 2 * pe * (1 - pe) * (1 - F) * 1 +
      ((1 - pe) ^ 2 + F * pe * (1 - pe)) * (1 - t) = 1 - (1 + F) * (s * t / (s + t)) := by
  intro pe
  have hst : 0 < s + t := by linarith
  have hpe : 1 - pe = s / (s + t) := by
    simp only [pe]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, fun F => ?_⟩
  · rw [hpe]
    simp only [pe]
    field_simp
    ring
  · field_simp
    ring
  · rw [div_le_iff₀ hst]
    nlinarith [mul_le_mul_of_nonneg_left ht1 hs.le, mul_le_mul_of_nonneg_right hs1 ht.le]
  · rw [hpe]
    simp only [pe]
    field_simp
    ring

end MathlibExt.Biology.PopulationGenetics.SegregationalLoad

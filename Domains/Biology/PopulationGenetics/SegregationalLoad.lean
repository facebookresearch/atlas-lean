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

With viabilities `1 - s`, `1`, `1 - t` and `p_e = t / (s + t)` (the overdominant equilibrium
frequency, as context), the mean viability under random mating is `1 - s t / (s + t)`, the load
`s t / (s + t)` is at most `1/2`, and inbreeding at coefficient `F` multiplies the load by `1 + F`
(`segregationalLoad`).

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (Section II.8, equation (II-119);
Chapter II, Exercise 14; Section V.14, equation (V-48))][felsenstein2019teg].
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.SegregationalLoad

/-- **Segregational load at an overdominant equilibrium.** Let the genotypes `AA`, `Aa`, `aa`
have viabilities $1 - s$, $1$, $1 - t$ with $0 < s \le 1$ and $0 < t \le 1$, and let
$p_e = t/(s + t)$ and $q_e = 1 - p_e$. (Under random mating $p_e$ is the overdominant equilibrium
allele frequency; this theorem uses only its value and does not prove that it is an equilibrium.)
Then:

1. the mean viability at `p_e` is
   `1 - s p_e² - t (1 - p_e)² = 1 - s t / (s + t)`, so the segregational load, the reduction
   relative to the fittest genotype `Aa`, is `s t / (s + t)`;
2. this load is half the harmonic mean `2 / (1/s + 1/t)` of `s` and `t`, and is at most `1/2`;
3. for any real $F$, with the weights $p_e^2 + Fp_eq_e$, $2p_eq_e(1 - F)$ and $q_e^2 + Fp_eq_e$
   on $AA$, $Aa$, $aa$, the weighted mean viability is $1 - (1 + F)\,st/(s + t)$; for a biological
   inbreeding coefficient $F$ these weights are the genotype frequencies under inbreeding, and
   complete inbreeding ($F = 1$) doubles the load.

Source: [J. Felsenstein, *Theoretical Evolutionary Genetics* (Section II.8, subsection
"Segregational load", equation (II-119), p. 99; Chapter II, Exercise 14, p. 135, for the bound
$1/2$; Section V.14, equation (V-48), p. 244)][felsenstein2019teg]; item 3's value at $p_e$ follows
from (V-48) and (II-119) and is derived here. -/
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

end Domains.Biology.PopulationGenetics.SegregationalLoad

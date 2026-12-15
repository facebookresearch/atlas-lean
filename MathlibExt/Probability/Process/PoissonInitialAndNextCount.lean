/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

/-! # Splitting a shared Poisson clock at a deterministic time -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal

namespace ProbabilityTheory

/-- **The first two subintervals of a Poisson clock.** For a unit-rate Poisson process $N$ and
$0\leq s\leq t$, the counts $N(s)$ and $N(t)-N(s)$ have independent Poisson laws with means $s$
and $t-s$. The law is a product even if one mean is zero.

Source: derived here from the starting value, increment laws and independent increments. -/
theorem IsPoissonProcess.hasLaw_initial_and_next_count {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ}
    (hN : IsPoissonProcess N 1 P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ (N s ω, N t ω - N s ω))
      ((poissonMeasure s).prod (poissonMeasure (t - s))) P := by
  have he : N s =ᵐ[P] fun ω ↦ N s ω - N 0 ω := by
    filter_upwards [hN.ae_zero] with ω hω using by simp [hω]
  have h₁ : HasLaw (N s) (poissonMeasure s) P := by
    have hs := hN.hasLaw_sub (s := 0) (t := s) zero_le
    simpa using hs.congr he
  have h₂ : HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (t - s)) P := by
    simpa only [one_mul] using hN.hasLaw_sub hst
  have hind : IndepFun (fun ω ↦ N s ω - N 0 ω) (fun ω ↦ N t ω - N s ω) P :=
    hN.hasIndepIncrements.indepFun_sub_sub (r := 0) zero_le hst
  exact IndepFun.hasLaw_prod h₁ h₂ (hind.congr he.symm .rfl)

/-- **Common and excess counts over a fixed interval.** Let $N$ be a unit-rate Poisson process
and let $a,b,\Delta\geq 0$. Then $N(\min(a,b)\Delta)$ and
$N(\max(a,b)\Delta)-N(\min(a,b)\Delta)$ are independent Poisson counts of means
$\min(a,b)\Delta$ and $(\max(a,b)-\min(a,b))\Delta$, respectively. Count subtraction
is truncated at zero.

Source: derived here by cutting the shared clock at $\min(a,b)\Delta$. -/
theorem IsPoissonProcess.hasLaw_common_and_excess_count {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ}
    (hN : IsPoissonProcess N 1 P) (a b Δ : ℝ≥0) :
    HasLaw (fun ω ↦ (N (min a b * Δ) ω, N (max a b * Δ) ω - N (min a b * Δ) ω))
      ((poissonMeasure (min a b * Δ)).prod (poissonMeasure ((max a b - min a b) * Δ))) P := by
  rw [tsub_mul]
  exact hN.hasLaw_initial_and_next_count
    (mul_le_mul_of_nonneg_right (min_le_max : min a b ≤ max a b) zero_le)

end ProbabilityTheory

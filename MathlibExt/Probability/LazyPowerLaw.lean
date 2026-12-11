/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# A lazy discrete power law

Half the mass is at zero. The remaining mass is normalized on the positive integers, not on
all nonnegative integers: zero represents a one-step pause in the walk application.
-/

@[expose] public section

open scoped ENNReal

namespace ProbabilityTheory

private noncomputable def weight (a : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ a)⁻¹)

private noncomputable def positivePart (a : ℝ) (ha : 1 < a) : PMF ℕ :=
  PMF.normalize (weight a) (by
    intro h
    have h₀ := (ENNReal.tsum_eq_zero.mp h) 0
    simp [weight] at h₀) (by
    have hs := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.mpr ha)
    exact hs.tsum_ofReal_ne_top)

/-- **Lazy power-law distribution.** For real exponent `a > 1`, the mass at zero is `1/2` and the
mass at each positive integer `d` is `d⁻ᵃ / (2 ∑_{j≥1} j⁻ᵃ)`.

Sources: Clementi, d'Amore, Giakkoupis and Natale, *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Definition 3.3, equation (3). -/
noncomputable def lazyPowerLaw (a : ℝ) (ha : 1 < a) : PMF ℕ :=
  ⟨fun | 0 => 2⁻¹ | n + 1 => (2 : ℝ≥0∞)⁻¹ * positivePart a ha n,
    by
      apply CompleteLattice.summable.hasSum_iff.mpr
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      change (2 : ℝ≥0∞)⁻¹ + (∑' n, (2 : ℝ≥0∞)⁻¹ * positivePart a ha n) = 1
      rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      norm_num⟩

/-- For every real exponent `a > 1`, the probability of a zero draw is exactly `1/2`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, (3). -/
@[simp] theorem lazyPowerLaw_zero (a : ℝ) (ha : 1 < a) :
    lazyPowerLaw a ha 0 = (2 : ℝ≥0∞)⁻¹ := rfl

/-- For `a > 1` and natural `n`, the probability of drawing `n + 1` is half its inverse-power
weight divided by the sum of the positive-integer weights.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, (3). -/
theorem lazyPowerLaw_succ (a : ℝ) (ha : 1 < a) (n : ℕ) :
    lazyPowerLaw a ha (n + 1) = (2 : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ a)⁻¹) /
        ∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ a)⁻¹)) := rfl

end ProbabilityTheory

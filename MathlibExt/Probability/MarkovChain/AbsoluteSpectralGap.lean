/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Inv
public import MathlibExt.Probability.DirichletForm.SpectralGap

/-!
# Absolute spectral gap of a finite reversible chain

The Rayleigh quotients and squared norms use the stationary weights, not the unweighted
Euclidean pairing. The absolute Rayleigh supremum distinguishes the absolute gap from the
ordinary gap even when the chain has negative eigenvalues.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.AbsoluteSpectralGap

variable {S : Type*} [Fintype S]

/-- The real pairing of two functions on a finite state space, with weights `π`. -/
noncomputable def weightedPairing (π f g : S → ℝ) : ℝ := ∑ x, π x * f x * g x

/-- The weighted pairing is the sum of the pointwise weighted products. -/
theorem weightedPairing_eq_sum (π f g : S → ℝ) :
    weightedPairing π f g = ∑ x, π x * f x * g x := by
  rw [weightedPairing]

/-- The nonzero functions with zero mean under the weights `π`. -/
abbrev MeanZeroVector (π : S → ℝ) := {f : S → ℝ // f ≠ 0 ∧ ∑ x, π x * f x = 0}

/-- The absolute Rayleigh quotient of a function for a transition matrix. -/
noncomputable def absRayleigh (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  |weightedPairing π f (P *ᵥ f)| / weightedPairing π f f

/-- The absolute Rayleigh quotient divides the modulus of the pairing by the squared norm. -/
theorem absRayleigh_eq (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    absRayleigh π P f = |weightedPairing π f (P *ᵥ f)| / weightedPairing π f f := by
  rw [absRayleigh]

/-- The supremum of the absolute Rayleigh quotients on nonzero mean-zero functions. -/
noncomputable def contractionFactor (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup (Set.range fun f : MeanZeroVector π => absRayleigh π P f.val)

/-- The contraction factor is the supremum of the absolute Rayleigh quotients. -/
theorem contractionFactor_eq_sSup (π : S → ℝ) (P : Matrix S S ℝ) :
    contractionFactor π P = sSup (Set.range fun f : MeanZeroVector π => absRayleigh π P f.val) := by
  rw [contractionFactor]

/-- The supremum of the weighted norm ratios on nonzero mean-zero functions. -/
noncomputable def l2ContractionFactor (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup (Set.range fun f : MeanZeroVector π =>
    √(weightedPairing π (P *ᵥ f.val) (P *ᵥ f.val) / weightedPairing π f.val f.val))

/-- The weighted norm ratio is the square root of the quotient of squared norms. -/
theorem l2ContractionFactor_eq_sSup (π : S → ℝ) (P : Matrix S S ℝ) :
    l2ContractionFactor π P = sSup (Set.range fun f : MeanZeroVector π =>
      √(weightedPairing π (P *ᵥ f.val) (P *ᵥ f.val) / weightedPairing π f.val f.val)) := by
  rw [l2ContractionFactor]

/-- The upper signed Rayleigh supremum on mean-zero functions; for a finite reversible chain
on at least two states this is the second eigenvalue, counted with multiplicity. -/
noncomputable def secondEigenvalue (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup (Set.range fun f : MeanZeroVector π =>
    weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val)

/-- The second eigenvalue's variational expression uses the signed numerator. -/
theorem secondEigenvalue_eq_sSup (π : S → ℝ) (P : Matrix S S ℝ) :
    secondEigenvalue π P = sSup (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) := by
  rw [secondEigenvalue]

/-- The absolute spectral gap is one minus the absolute contraction factor. -/
noncomputable def absoluteGap (π : S → ℝ) (P : Matrix S S ℝ) : ℝ := 1 - contractionFactor π P

/-- The absolute gap is computed from the absolute Rayleigh supremum, not the signed one. -/
theorem absoluteGap_eq_one_sub (π : S → ℝ) (P : Matrix S S ℝ) :
    absoluteGap π P = 1 - contractionFactor π P := by
  rw [absoluteGap]

/-- The relaxation time is the extended nonnegative reciprocal of the absolute spectral gap. -/
noncomputable def relaxationTime (π : S → ℝ) (P : Matrix S S ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (absoluteGap π P))⁻¹

/-- The extended-real reciprocal gives the relaxation time and allows an infinite value. -/
theorem relaxationTime_eq_inv (π : S → ℝ) (P : Matrix S S ℝ) :
    relaxationTime π P = (ENNReal.ofReal (absoluteGap π P))⁻¹ := by
  rw [relaxationTime]

/-- A chain with zero absolute gap has infinite relaxation time. -/
theorem relaxationTime_eq_top_of_gap_eq_zero {π : S → ℝ} {P : Matrix S S ℝ}
    (h : absoluteGap π P = 0) : relaxationTime π P = ⊤ := by
  simp [relaxationTime_eq_inv, h]

/-- A reversible stochastic matrix does not increase the squared norm under nonnegative
stationary weights. This inequality holds without the mean-zero assumption. -/
theorem weightedPairing_mulVec_self_le [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (f : S → ℝ) : weightedPairing π (P *ᵥ f) (P *ᵥ f) ≤ weightedPairing π f f := by
  simpa only [weightedPairing, pow_two, mul_assoc] using
    PoincareMixing.sum_mul_sq_mulVec_le hπ hP hrev f

end MathlibExt.Probability.AbsoluteSpectralGap

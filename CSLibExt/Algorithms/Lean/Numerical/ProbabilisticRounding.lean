/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Probabilistic rounding error analysis

The model assumes that the relative errors of operation occurrences in a computation are mutually
independent and centered. It does not assert that deterministic round-to-nearest produces such
errors for arbitrary inputs. In particular, two occurrences of the same operation on the same
operands have the same error, and computed operands may depend on earlier rounding errors.

## References

* Nicholas J. Higham and Theo Mary, *A New Approach to Probabilistic Rounding Error Analysis*,
  SIAM J. Sci. Comput. 41(5) (2019), A2815–A2835, equation (1.2) and Section 2, Model 2.1 and
  the discussion following it. <https://eprints.maths.manchester.ac.uk/2673/1/paper.pdf>
-/

public section

namespace Cslib.Algorithms.Lean.FloatingPoint

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Probabilistic model of rounding errors.** On a probability space with measure $\mu$, let
$x_i(\omega)$ be the exact result of operation occurrence $i$ on its given operands, before the
result is rounded. The real errors $\delta_i$ are measurable, mutually independent and have mean
zero; no identical distribution is required. At each outcome the error is
$(\mathrm{fl}_p(x_i) - x_i) / x_i$, with value zero at $x_i = 0$. Exact operations have zero error
by the quotient formula. The multiplicative identity $\mathrm{fl}_p(x_i) = x_i(1 + \delta_i)$ and
the bound $|\delta_i| \le 2^{-p}$ are consequences proved in `isIndependentRoundingModel_iff`,
not additional clauses of this definition.

Rounding is binary to nearest, ties to even, with unbounded exponent (no underflow or overflow).
The natural precision $p = 0$ uses the formal extension of `fl`, not a floating-point format.
The index type may be empty (the model then holds vacuously).

Source: Nicholas J. Higham and Theo Mary, *A New Approach to Probabilistic Rounding Error
Analysis*, equation (1.2) and Section 2, Model 2.1. -/
def IsIndependentRoundingModel (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ)
    (x δ : ι → Ω → ℝ) : Prop :=
  (∀ i, Measurable (δ i)) ∧ iIndepFun δ μ ∧ (∀ i, ∫ ω, δ i ω ∂μ = 0) ∧
    ∀ i ω, δ i ω = (fl p (x i ω) - x i ω) / x i ω

/-- **Characterization by multiplicative errors.** On a probability space, the independent rounding
model for natural precision $p$ holds exactly when the real errors are measurable, mutually
independent, have mean zero, and at every occurrence and outcome satisfy the multiplicative
rounding equation, the bound $|\delta_i| \le 2^{-p}$, and the convention $\delta_i = 0$ when
$x_i = 0$. The relative error bound for `fl` makes the bound automatic from the other pointwise
conditions. -/
theorem isIndependentRoundingModel_iff {p : ℕ} {x δ : ι → Ω → ℝ} :
    IsIndependentRoundingModel μ p x δ ↔
      (∀ i, Measurable (δ i)) ∧ iIndepFun δ μ ∧ (∀ i, ∫ ω, δ i ω ∂μ = 0) ∧
        ∀ i ω, fl p (x i ω) = x i ω * (1 + δ i ω) ∧
          |δ i ω| ≤ 2 ^ (-(p : ℤ)) ∧ (x i ω = 0 → δ i ω = 0) := by
  constructor
  · rintro ⟨hmeas, hindep, hmean, hδ⟩
    refine ⟨hmeas, hindep, hmean, fun i ω ↦ ?_⟩
    rw [hδ i ω]
    by_cases hx : x i ω = 0
    · simp [hx, fl_zero]
    · refine ⟨?_, ?_, fun h ↦ (hx h).elim⟩
      · rw [mul_add, mul_one, mul_div_cancel₀ _ hx]
        abel
      · rw [abs_div, div_le_iff₀ (abs_pos.2 hx)]
        exact abs_fl_sub_le _
  · rintro ⟨hmeas, hindep, hmean, hδ⟩
    refine ⟨hmeas, hindep, hmean, fun i ω ↦ ?_⟩
    obtain ⟨heq, -, hzero⟩ := hδ i ω
    by_cases hx : x i ω = 0
    · simp [hx, hzero hx]
    · apply (eq_div_iff hx).2
      rw [heq, mul_add, mul_one]
      ring

end Cslib.Algorithms.Lean.FloatingPoint

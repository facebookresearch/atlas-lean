/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Flows of bounded linear operators

For a bounded linear operator `L` on a real Banach space `E`, the flow `t ↦ exp(t L) f` solves
`∂ₜ f = L f` with initial value `f` (`hasDerivAt_linearFlow`). A bounded linear functional `φ`
with `φ ∘ L = 0` is constant along the flow (`apply_linearFlow_eq`), and the flow satisfies the
integrated equation `exp(t L) f - f = L (∫₀ᵗ exp(s L) f ds)` (`linearFlow_sub`). In a complete
normed algebra, the exponential series of `t a` splits after its term of order `k` as a
polynomial in `a` plus `t^(k+1) a^(k+1) R` (`exp_smul_eq_sum_add`).

## Main definitions

* `linearFlow`: the flow `t ↦ exp(t L) f` of a bounded linear operator `L`.

## Main results

* `hasDerivAt_linearFlow`: the flow solves the equation; it starts at its initial value and is
  continuous in time (`linearFlow_zero`, `continuous_linearFlow`, undocumented).
* `apply_linearFlow_eq`: conserved functionals.
* `linearFlow_sub`: the integrated equation.
* `exp_smul_eq_sum_add`: the split exponential series.
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.LinearFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Flow of a bounded linear operator.** For a bounded linear operator `L` on a real normed
space, the flow `t ↦ exp(t L) f` from `f`, with `exp` the exponential series of operators; on an
incomplete space that series may have no sum, and `exp(t L)` is then read as `0`.

Source: introduced here, for the solution operator `exp(t L)` of the linear equation `x' = L x`
of G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, 2012, Section 3.1, which is stated there for
matrices. -/
noncomputable def linearFlow (L : E →L[ℝ] E) (t : ℝ) (f : E) : E :=
  NormedSpace.exp (t • L) f

-- **The flow of a bounded linear operator starts at its initial value.** `exp(0 L) f = f`.
theorem linearFlow_zero (L : E →L[ℝ] E) (f : E) : linearFlow L 0 f = f := by
  change NormedSpace.exp ((0 : ℝ) • L) f = f
  rw [zero_smul ℝ L, NormedSpace.exp_zero]
  rfl

/-- **The flow of a bounded linear operator solves the linear equation.** On a real Banach space,
the derivative of `s ↦ exp(s L) f` at `t` is `L (exp(t L) f)`.

Source: derived here, from the derivative of the exponential. -/
theorem hasDerivAt_linearFlow [CompleteSpace E] (L : E →L[ℝ] E) (f : E) (t : ℝ) :
    HasDerivAt (fun s => linearFlow L s f) (L (linearFlow L t f)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
  have := (ContinuousLinearMap.apply ℝ E f).hasFDerivAt.comp_hasDerivAt t h
  simpa [linearFlow, Function.comp_def] using this

-- **The flow of a bounded linear operator is continuous in time.**
theorem continuous_linearFlow [CompleteSpace E] (L : E →L[ℝ] E) (f : E) :
    Continuous fun s => linearFlow L s f :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_linearFlow L f t).continuousAt

/-- **Conserved functionals of a linear flow.** On a real Banach space, if a bounded linear
functional `φ` vanishes on the range of `L`, then `φ (exp(t L) f) = φ f` for every time `t`.

Source: derived here. -/
theorem apply_linearFlow_eq [CompleteSpace E] {L : E →L[ℝ] E} {φ : E →L[ℝ] ℝ}
    (hφ : ∀ g, φ (L g) = 0) (f : E) (t : ℝ) : φ (linearFlow L t f) = φ f := by
  have hd : ∀ s, HasDerivAt (fun s => φ (linearFlow L s f)) 0 s := fun s => by
    have := φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_linearFlow L f s)
    simpa [Function.comp_def, hφ] using this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) fun s => (hd s).deriv
  rw [this t 0, linearFlow_zero]

/-- **Integrated equation of a linear flow.** On a real Banach space,
`exp(t L) f - f = L (∫₀ᵗ exp(s L) f ds)`.

Source: derived here, from the fundamental theorem of calculus. -/
theorem linearFlow_sub [CompleteSpace E] (L : E →L[ℝ] E) (f : E) (t : ℝ) :
    linearFlow L t f - f = L (∫ s in (0 : ℝ)..t, linearFlow L s f) := by
  have hc := continuous_linearFlow L f
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hasDerivAt_linearFlow L f s) ((L.continuous.comp hc).intervalIntegrable _ _)
  rw [linearFlow_zero] at h
  rw [← h, ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]

open scoped Nat in
/-- **Splitting the exponential series.** In a complete normed real algebra, for every `a`, `t`
and `k` there is `R` with
`exp(t a) = ∑_{n ≤ k} (tⁿ / n!) aⁿ + t^(k+1) a^(k+1) R`.

Source: derived here, from the exponential series. -/
theorem exp_smul_eq_sum_add {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) (t : ℝ) (k : ℕ) :
    ∃ R : A, NormedSpace.exp (t • a) =
      ∑ n ∈ Finset.range (k + 1), ((n ! : ℝ)⁻¹ * t ^ n) • a ^ n +
        (t ^ (k + 1)) • (a ^ (k + 1) * R) := by
  set y := t • a
  have hsum := NormedSpace.expSeries_summable' (𝕂 := ℝ) y
  have hb : Summable fun i : ℕ => (((i + (k + 1))! : ℝ)⁻¹) • y ^ i := by
    refine Summable.of_norm_bounded (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) y) fun i => ?_
    rw [norm_smul, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right i _))
  refine ⟨∑' i : ℕ, (((i + (k + 1))! : ℝ)⁻¹) • y ^ i, ?_⟩
  rw [NormedSpace.exp_eq_tsum ℝ]
  beta_reduce
  rw [← hsum.sum_add_tsum_nat_add (k + 1)]
  congr 1
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_pow, smul_smul]
  · have : ∀ i : ℕ, (((i + (k + 1))! : ℝ)⁻¹) • y ^ (i + (k + 1)) =
        y ^ (k + 1) * ((((i + (k + 1))! : ℝ)⁻¹) • y ^ i) := fun i => by
      rw [mul_smul_comm, pow_add, (Commute.pow_pow_self y i (k + 1)).eq]
    rw [tsum_congr this, hb.tsum_mul_left, smul_pow, smul_mul_assoc]

end MathlibExt.Analysis.ODE.LinearFlow

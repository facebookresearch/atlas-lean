/-
Copyright (c) the Sphere-Packing-Lean contributors. The source file carries no
copyright line of its own; the project is licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/ForMathlib/ExpPiIMulMulI.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved into the namespace
`MathlibExt.QSeries`; adapted the proofs to the current Mathlib API.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Imaginary-axis exponential weights

Rewrite and norm lemmas for the exponential weights arising on the imaginary axis.
-/

namespace MathlibExt.QSeries


open Complex
open scoped Complex

/-- If `δ ≤ Im z` then `‖exp (2π i * n * z)‖ ≤ (exp (-2π * δ)) ^ n` for all `n : ℕ`. -/
public lemma norm_cexp_two_pi_I_mul_nat_mul_le_pow_of_le_im (n : ℕ) {δ : ℝ} {z : ℂ}
    (hδ : δ ≤ z.im) :
    ‖cexp (2 * Real.pi * Complex.I * (n : ℂ) * z)‖ ≤ (Real.exp (-2 * Real.pi * δ)) ^ n := by
  have hbase : ‖cexp (2 * Real.pi * Complex.I * z)‖ ≤ Real.exp (-2 * Real.pi * δ) := by
    rw [show ‖cexp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-2 * Real.pi * z.im) by
      simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_left_comm, mul_comm]]
    exact Real.exp_le_exp.2 (by nlinarith [hδ, Real.pi_pos])
  simpa [show 2 * Real.pi * Complex.I * (n : ℂ) * z = (n : ℂ) * (2 * Real.pi * Complex.I * z)
    from by ac_rfl, norm_pow, Complex.exp_nat_mul (2 * Real.pi * Complex.I * z) n] using
    pow_le_pow_left₀ (norm_nonneg _) hbase n


end MathlibExt.QSeries

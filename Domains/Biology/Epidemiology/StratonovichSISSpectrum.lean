/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.StratonovichSIS
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Laguerre–Whittaker expansion for the transformed SIS transition density

The finite sum describes the discrete spectrum. The integral is over the positive
continuous-spectrum parameter. The Whittaker mode is characterized by its ODE and
its standard normalization at infinity rather than an opaque placeholder.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorems 2–3.
-/

@[expose] public section

open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Domains.Biology.Epidemiology.StratonovichSIS

/-- The finite set of nonnegative indices `n < (Ā+1)/2` in the discrete spectrum.

Derived here: the natural ceiling gives the source's strict upper cutoff, including
when `(Ā+1)/2` is an integer.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def discreteIndices (p : Params) : Finset ℕ :=
  Finset.range (Nat.ceil ((abar p + 1) / 2))

/-- The discrete index set uses a strict, not weak, upper cutoff.

Derived here from the ceiling characterization.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
theorem mem_discreteIndices (p : Params) (n : ℕ) :
    n ∈ discreteIndices p ↔ (n : ℝ) < (abar p + 1) / 2 := by
  simp [discreteIndices, Nat.lt_ceil]

/-- The source's parameter `α_n` of the generalized Laguerre polynomial.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def modeAlpha (p : Params) (n : ℕ) : ℝ := abar p + 1 - 2 * (n : ℝ)

/-- The eigenvalue in the discrete part of the expansion.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def discreteRate (p : Params) (n : ℕ) : ℝ :=
  p.sigma ^ 2 / 2 * (n : ℝ) * (abar p + 1 - n)

/-- Every nonzero discrete mode in the source range has a strictly positive decay rate
when the noise amplitude is nonzero.

Derived here from the strict mode cutoff and positivity of each factor.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and equation (3.34). -/
theorem discreteRate_pos (p : Params) (hs : p.sigma ≠ 0) {n : ℕ}
    (hn : n ∈ discreteIndices p) (h₀ : 0 < n) : 0 < discreteRate p n := by
  have hc := (mem_discreteIndices p n).1 hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 h₀
  exact mul_pos (mul_pos (div_pos (sq_pos_of_ne_zero hs) (by norm_num)) hn') (by linarith)

/-- The eigenvalue for continuous spectral parameter `η`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def continuousRate (p : Params) (eta : ℝ) : ℝ :=
  p.sigma ^ 2 / 2 * (((abar p + 1) / 2) ^ 2 + eta ^ 2)

/-- The continuous spectrum is bounded below by its strictly positive endpoint
when `Ā+1 > 0` and the noise amplitude is nonzero.

Derived here by separating the nonnegative `η²` contribution.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and equation (3.34). -/
theorem continuousRate_gap (p : Params) (hs : p.sigma ≠ 0) (ha : 0 < abar p + 1) (eta : ℝ) :
    0 < continuousRate p 0 ∧ continuousRate p 0 ≤ continuousRate p eta := by
  have hσ := div_pos (sq_pos_of_ne_zero hs) (show (0 : ℝ) < 2 by norm_num)
  have ha' : 0 < (abar p + 1) / 2 := div_pos ha (by norm_num)
  unfold continuousRate
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero]
  exact ⟨mul_pos hσ (pow_pos ha' _),
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg eta)) hσ.le⟩

/-- The generalized Laguerre polynomial as a finite sum, using the standard rising
Pochhammer polynomial for each coefficient.

Derived here: a rising factorial of length `k` contains exactly `k` factors; in
particular the zero-length factor is one.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def laguerreValue (n : ℕ) (alpha x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), (ascPochhammer ℝ (n - m)).eval (alpha + m + 1) /
    ((n - m).factorial * (m.factorial : ℝ)) * (-x) ^ m

/-- The term of the discrete spectral sum before multiplication by `x^Ā exp(-x)`.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def discreteTerm (p : Params) (n : ℕ) (t x₀ x : ℝ) : ℝ :=
  let α := modeAlpha p n
  (n.factorial * α / Real.Gamma (α + n + 1)) * Real.exp (-discreteRate p n * t) *
    (x * x₀) ^ (-(n : ℝ)) * laguerreValue n α x₀ * laguerreValue n α x

/-- The discrete zero-mode contribution, after multiplying by the unnormalized weight,
is exactly the unit-rate gamma density, for positive shape and `x > 0`.

Derived here using `L₀=1` and the gamma recurrence.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and equation (3.10). -/
theorem discreteTerm_zero_eq_gamma (p : Params) (ha : 0 < abar p + 1) {x : ℝ} (hx : 0 < x)
    (t x₀ : ℝ) :
    x ^ abar p * Real.exp (-x) * discreteTerm p 0 t x₀ x =
      gammaPDFReal (abar p + 1) 1 x := by
  have ha' : abar p + 1 - 1 = abar p := by ring
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hΓ := Real.Gamma_add_one ha.ne'
  have hL (a y : ℝ) : laguerreValue 0 a y = 1 := by
    norm_num [laguerreValue, ascPochhammer_zero, Finset.sum_range_succ]
  simp only [discreteTerm, discreteRate, modeAlpha, Nat.factorial_zero, Nat.cast_zero,
    Nat.cast_one, mul_zero, zero_mul, sub_zero, add_zero, neg_zero, Real.exp_zero,
    Real.rpow_zero, hL, one_mul, mul_one, gammaPDFReal, ite_eq_left hx.le, Real.one_rpow,
    ha', hΓ]
  field_simp

/-- The real Whittaker function with parameters `(1+Ā/2, iη)`, specified by its
second-order equation and the usual normalization `W ∼ x^(1+Ā/2) exp(-x/2)` at infinity.
Only positive arguments are used.

Derived here: the ODE is real after substituting the imaginary spectral parameter.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2 and (3.14)–(3.18). -/
def IsSpectralWhittaker (p : Params) (eta : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w (Ioi 0) ∧
    (∀ x > 0, deriv (deriv w) x +
      (-1 / 4 + (1 + abar p / 2) / x + (1 / 4 + eta ^ 2) / x ^ 2) * w x = 0) ∧
    Tendsto (fun x => w x / (x ^ (1 + abar p / 2) * Real.exp (-x / 2))) atTop (𝓝 1)

/-- The normalized continuous backward mode.

Derived here: the conjugate gamma factors in `G(η)²` are written as the squared
norm of one complex Gamma value.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2,
definitions of `G` and `h`. -/
noncomputable def continuousMode (p : Params) (w : ℝ → ℝ → ℝ) (eta x : ℝ) : ℝ :=
  let z : ℂ := (↑(-(abar p + 1) / 2 : ℝ) : ℂ) + (eta : ℂ) * Complex.I
  let g := Real.sqrt (Real.Gamma (abar p + 1) * eta * Real.sinh (2 * Real.pi * eta) *
    ‖Complex.Gamma z‖ ^ 2 / Real.pi ^ 2)
  g * x ^ (-1 - abar p / 2) * Real.exp (x / 2) * w eta x

/-- The backward generator in scaled odds associated with the transformed Itô drift
and diffusion coefficient in (3.6).

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, equations (3.6) and (3.13). -/
noncomputable def backwardGenerator (p : Params) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  p.sigma ^ 2 / 2 * (x ^ 2 * deriv (deriv f) x + (abar p + 2 - x) * x * deriv f x)

/-- The formal spectral expression: a discrete sum and a continuous integral.
Its identification with the transformed transition density applies for `t > 0`,
`x₀,x > 0`, positive noise amplitude, and `Ā+1 > 0`. It also requires a family
satisfying `IsSpectralWhittaker` at every `η > 0` and integrability of the continuous
integrand, as specified in the analytic statement.

Source: Otunuga, <https://doi.org/10.1016/j.chaos.2021.110983>, Theorem 2. -/
noncomputable def transformedSpectralDensity (p : Params) (w : ℝ → ℝ → ℝ)
    (t x₀ x : ℝ) : ℝ :=
  x ^ abar p * Real.exp (-x) * (∑ n ∈ discreteIndices p, discreteTerm p n t x₀ x) +
    gammaPDFReal (abar p + 1) 1 x *
      ∫ eta in Ioi (0 : ℝ), Real.exp (-continuousRate p eta * t) *
        continuousMode p w eta x₀ * continuousMode p w eta x

end Domains.Biology.Epidemiology.StratonovichSIS

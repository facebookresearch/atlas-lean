/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Analysis.ODE.ScalarRelaxation
public import Domains.Biology.Biophysics.Pharmacodynamics.EffectCompartment
public import Domains.Biology.Biophysics.Pharmacodynamics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Analysis.ODE.ForwardLinear
import MathlibExt.LinearAlgebra.Matrix.HermitianTraceExp
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Tactic

/-!
# Three-compartment mammillary model with an effect site

A central compartment of volume `V₁` exchanges drug with a fast peripheral compartment of volume
`V₂` and a slow peripheral compartment of volume `V₃` through the intercompartmental clearances
`Q₂` and `Q₃`, and eliminates it with clearance `CL` (`Params`). With concentrations
`Cᵢ = Aᵢ / Vᵢ` and infusion rate `u` into the central compartment, the amounts solve
`A₁' = u - CL C₁ - Q₂ (C₁ - C₂) - Q₃ (C₁ - C₃)`, `A₂' = Q₂ (C₁ - C₂)` and
`A₃' = Q₃ (C₁ - C₃)` (`IsSolution`), the linear system `A' = M A + u e₁` of the rate matrix `M`
(`rateMatrix`). The effect-site concentration lags the plasma concentration `C_p = C₁` through
`C_e' = k_e0 (C_p - C_e)`: it is the effect-compartment concentration `effectConc`, and the drug
effect is the baseline-plus-increment Hill response `response` of it. Target-controlled infusion
computes the input that makes the model follow a plasma or effect-site target (`tciRate`).

The eigenvalues of `M` are found by symmetrizing it with the square roots of the volumes: the
symmetric matrix has an orthonormal eigenbasis (the spectral theorem), each of its eigenspaces is
a line, so its three eigenvalues are distinct, and its quadratic form is negative definite. An
eigenvalue `μ` other than `-Q₂ / V₂` and `-Q₃ / V₃` solves a secular equation whose two sides
differ by a strictly monotone function between these points, so at most one eigenvalue lies in
each interval they cut out; this places the exit rates `Q₂ / V₂` and `Q₃ / V₃` of the peripheral
compartments between the negatives of the eigenvalues.

## Main definitions

* `Params`: the volumes and clearances.
* `IsSolution`: the amount equations, with derivatives taken within `t ≥ 0`.
* `rateMatrix`: the rate matrix of the amount equations, in microconstants.
* `tciRate`: the infusion rate that makes the plasma concentration follow a target.

## Main results

* `three_compartment_effect_site`: linearity with nonnegative off-diagonal coupling, existence
  and uniqueness, nonnegativity and the mass balance; the effect site; the tri-exponential bolus
  response with interlacing exponents; the equilibration half-time; and target-controlled
  infusion for plasma and effect-site targets.

## References

* M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and
  pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558, sections
  "Compartmental Modelling" (with Fig. 2), "Cardiovascular System" and "PD Modelling".
-/

@[expose] public section

open Real Set Matrix MeasureTheory Polynomial

namespace Domains.Biology.Biophysics.ThreeCompartmentEffectSite

open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation hasDerivAt_relaxation)
open MathlibExt.Biology.Biophysics.Pharmacodynamics (response response_bounds)
open MathlibExt.Biology.Biophysics.Pharmacodynamics.EffectCompartment
  (effectConc effectConc_zero eq_effectConc_of_ode effectConc_nonneg)
open MathlibExt.Analysis.ODE.Caratheodory (matrixOperator matrixOperator_apply
  exp_matrixOperator_apply)
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount amount_eq_of_ne_zero amount_bolus
  amount_bolus_add_halfLife)

/-- **Parameters of the three-compartment mammillary model.** The volume `V₁` of the central
compartment, the volumes `V₂` and `V₃` of the fast and slow peripheral compartments, the
intercompartmental clearances `Q₂` and `Q₃` between the central compartment and each peripheral
one, and the elimination clearance `CL` from the central compartment. Any real values are
allowed; the model's volumes and clearances are positive.

Source: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and
pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558, section
"Compartmental Modelling" and Fig. 2. -/
structure Params where
  /-- The central volume. -/
  V₁ : ℝ
  /-- The volume of the fast peripheral compartment. -/
  V₂ : ℝ
  /-- The volume of the slow peripheral compartment. -/
  V₃ : ℝ
  /-- The intercompartmental clearance to the fast peripheral compartment. -/
  Q₂ : ℝ
  /-- The intercompartmental clearance to the slow peripheral compartment. -/
  Q₃ : ℝ
  /-- The elimination clearance. -/
  CL : ℝ

/-- **Rate matrix of the three-compartment mammillary model.** With the microconstants
`k₁₀ = CL / V₁`, `k₁₂ = Q₂ / V₁`, `k₂₁ = Q₂ / V₂`, `k₁₃ = Q₃ / V₁` and `k₃₁ = Q₃ / V₃`, the
matrix `!![-(k₁₀ + k₁₂ + k₁₃), k₂₁, k₃₁; k₁₂, -k₂₁, 0; k₁₃, 0, -k₃₁]`, whose rows and columns
`0`, `1`, `2` stand for the central, fast peripheral and slow peripheral compartments. Division
by zero gives `0`.

Source: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and
pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558, Fig. 2 (the rate
constants `k₁₀`, `k₁₂`, `k₂₁`, `k₁₃`, `k₃₁`). -/
noncomputable def rateMatrix (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p.CL / p.V₁ + p.Q₂ / p.V₁ + p.Q₃ / p.V₁), p.Q₂ / p.V₂, p.Q₃ / p.V₃;
     p.Q₂ / p.V₁, -(p.Q₂ / p.V₂), 0;
     p.Q₃ / p.V₁, 0, -(p.Q₃ / p.V₃)]

/-- **Amount equations of the three-compartment mammillary model.** `IsSolution p u A₁ A₂ A₃`
says that the amounts `A₁`, `A₂`, `A₃` in the central, fast peripheral and slow peripheral
compartments, with concentrations `Cᵢ = Aᵢ / Vᵢ`, solve at every `t ≥ 0`, with derivatives taken
within `t ≥ 0` (so one-sided at `t = 0`) and infusion rate `u` into the central compartment,
`A₁' = u - CL C₁ - Q₂ (C₁ - C₂) - Q₃ (C₁ - C₃)`, `A₂' = Q₂ (C₁ - C₂)` and
`A₃' = Q₃ (C₁ - C₃)`. Values at `t < 0` are unconstrained, and division by zero gives `0`.

Source: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and
pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558, section
"Compartmental Modelling" and Fig. 2. -/
def IsSolution (p : Params) (u : ℝ → ℝ) (A₁ A₂ A₃ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt A₁ (u t - p.CL * (A₁ t / p.V₁) - p.Q₂ * (A₁ t / p.V₁ - A₂ t / p.V₂) -
        p.Q₃ * (A₁ t / p.V₁ - A₃ t / p.V₃)) (Ici 0) t ∧
      HasDerivWithinAt A₂ (p.Q₂ * (A₁ t / p.V₁ - A₂ t / p.V₂)) (Ici 0) t ∧
      HasDerivWithinAt A₃ (p.Q₃ * (A₁ t / p.V₁ - A₃ t / p.V₃)) (Ici 0) t

/-- **Target-controlled infusion rate of the three-compartment mammillary model.** For a plasma
target `c`, a function `c'` (the target's derivative) and initial peripheral amounts `a₂` and
`a₃`, the infusion rate
`V₁ c'(t) + CL c(t) + Q₂ (c(t) - A₂(t) / V₂) + Q₃ (c(t) - A₃(t) / V₃)`, where `Aⱼ` is the
peripheral amount `relaxation (Qⱼ / Vⱼ) (fun s ↦ Qⱼ * c s) aⱼ` driven by the central
concentration `c`:
`Aⱼ(t) = aⱼ e^{-(Qⱼ / Vⱼ) t} + ∫ s in 0..t, e^{-(Qⱼ / Vⱼ) (t - s)} Qⱼ c(s)`, an oriented
interval integral that is `0` when its integrand is not integrable. Division by zero gives `0`.

Source: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and
pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558, sections
"Compartmental Modelling" (pharmacokinetic models used to calculate the infusion rates that
achieve and maintain a target concentration in plasma or at the effect site) and "Methods of
Drug Delivery" (target-controlled infusion). -/
noncomputable def tciRate (p : Params) (c c' : ℝ → ℝ) (a₂ a₃ t : ℝ) : ℝ :=
  p.V₁ * c' t + p.CL * c t +
    p.Q₂ * (c t - relaxation (p.Q₂ / p.V₂) (fun s ↦ p.Q₂ * c s) a₂ t / p.V₂) +
    p.Q₃ * (c t - relaxation (p.Q₃ / p.V₃) (fun s ↦ p.Q₃ * c s) a₃ t / p.V₃)

/-! ### Algebra of the symmetrized rate matrix

The symmetrized rate matrix (below) has the entries `a` (central diagonal), `s₂`, `s₃`
(couplings) and `-k₂`, `-k₃` (peripheral diagonal). An eigenvector `x` of it with eigenvalue
`μ` satisfies the three equations `a x₀ + s₂ x₁ + s₃ x₂ = μ x₀`, `s₂ x₀ - k₂ x₁ = μ x₁` and
`s₃ x₀ - k₃ x₂ = μ x₂`; these lemmas are about such solutions. -/

-- Two unit solutions with the same `μ` are never orthogonal: the first two equations give
-- `x₀ = g₀ x₁` and `x₂ = g₂ x₁` for numbers `g₀`, `g₂` that depend only on `μ`.
private theorem alg_not_orthogonal {a s₂ s₃ k₂ μ x0 x1 x2 y0 y1 y2 : ℝ} (hs₂ : s₂ ≠ 0)
    (hs₃ : s₃ ≠ 0) (hx0 : a * x0 + s₂ * x1 + s₃ * x2 = μ * x0)
    (hx1 : s₂ * x0 - k₂ * x1 = μ * x1) (hy0 : a * y0 + s₂ * y1 + s₃ * y2 = μ * y0)
    (hy1 : s₂ * y0 - k₂ * y1 = μ * y1) (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = 1) (hxy : x0 * y0 + x1 * y1 + x2 * y2 = 0) : False := by
  set g0 := (μ + k₂) / s₂
  set g2 := ((μ - a) * g0 - s₂) / s₃
  have ex0 : x0 = g0 * x1 := by
    simp only [g0]; field_simp; linarith
  have ey0 : y0 = g0 * y1 := by
    simp only [g0]; field_simp; linarith
  have ex2 : x2 = g2 * x1 := by
    rw [ex0] at hx0
    have h : s₃ * x2 = ((μ - a) * g0 - s₂) * x1 := by linear_combination hx0
    simp only [g2]
    rw [div_mul_eq_mul_div, eq_div_iff hs₃]
    linarith
  have ey2 : y2 = g2 * y1 := by
    rw [ey0] at hy0
    have h : s₃ * y2 = ((μ - a) * g0 - s₂) * y1 := by linear_combination hy0
    simp only [g2]
    rw [div_mul_eq_mul_div, eq_div_iff hs₃]
    linarith
  have hpos : 0 < g0 ^ 2 + 1 + g2 ^ 2 := by positivity
  rw [ex0, ex2] at hx
  rw [ey0, ey2] at hy
  rw [ex0, ex2, ey0, ey2] at hxy
  have h1 : x1 * y1 * (g0 ^ 2 + 1 + g2 ^ 2) = 0 := by linear_combination hxy
  rcases mul_eq_zero.1 h1 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [h] at hx; norm_num at hx
    · rw [h] at hy; norm_num at hy
  · exact hpos.ne' h

-- For the symmetrized entries (with `rᵢ = √Vᵢ`), the eigenvalue of a unit solution is the
-- quadratic form `-(CL z₀² + Q₂ (z₀ - z₁)² + Q₃ (z₀ - z₂)²)` with `zᵢ = xᵢ / rᵢ`, which is
-- negative.
private theorem alg_neg {r₁ r₂ r₃ Q₂ Q₃ CL μ x0 x1 x2 : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) (hQ₂ : 0 < Q₂) (hQ₃ : 0 < Q₃) (hCL : 0 < CL)
    (hx0 : -(CL + Q₂ + Q₃) / (r₁ * r₁) * x0 + Q₂ / (r₁ * r₂) * x1 + Q₃ / (r₁ * r₃) * x2 =
      μ * x0)
    (hx1 : Q₂ / (r₁ * r₂) * x0 - Q₂ / (r₂ * r₂) * x1 = μ * x1)
    (hx2 : Q₃ / (r₁ * r₃) * x0 - Q₃ / (r₃ * r₃) * x2 = μ * x2)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) : μ < 0 := by
  set q := CL * (x0 / r₁) ^ 2 + Q₂ * (x0 / r₁ - x1 / r₂) ^ 2 + Q₃ * (x0 / r₁ - x2 / r₃) ^ 2
    with hq
  have key : μ = -q := by
    have e : μ = x0 * (μ * x0) + x1 * (μ * x1) + x2 * (μ * x2) := by
      linear_combination (-μ) * hx
    rw [e, ← hx0, ← hx1, ← hx2, hq]
    field_simp
    ring
  have a1 : 0 ≤ CL * (x0 / r₁) ^ 2 := by positivity
  have a2 : 0 ≤ Q₂ * (x0 / r₁ - x1 / r₂) ^ 2 := by positivity
  have a3 : 0 ≤ Q₃ * (x0 / r₁ - x2 / r₃) ^ 2 := by positivity
  by_contra hμ'
  have hq0 : q ≤ 0 := by linarith [not_lt.mp hμ']
  have z0 : x0 / r₁ = 0 := by
    have : CL * (x0 / r₁) ^ 2 = 0 := by linarith
    simpa [hCL.ne'] using this
  have z1 : x0 / r₁ - x1 / r₂ = 0 := by
    have : Q₂ * (x0 / r₁ - x1 / r₂) ^ 2 = 0 := by linarith
    simpa [hQ₂.ne'] using this
  have z2 : x0 / r₁ - x2 / r₃ = 0 := by
    have : Q₃ * (x0 / r₁ - x2 / r₃) ^ 2 = 0 := by linarith
    simpa [hQ₃.ne'] using this
  rw [z0, zero_sub, neg_eq_zero] at z1 z2
  have e0 : x0 = 0 := by simpa [hr₁.ne'] using z0
  have e1 : x1 = 0 := by simpa [hr₂.ne'] using z1
  have e2 : x2 = 0 := by simpa [hr₃.ne'] using z2
  rw [e0, e1, e2] at hx
  norm_num at hx

-- With distinct peripheral entries `k₂ ≠ k₃`, neither `-k₂` nor `-k₃` is the `μ` of a unit
-- solution.
private theorem alg_not_pole {a s₂ s₃ k₂ k₃ μ x0 x1 x2 : ℝ} (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0)
    (hk : k₂ ≠ k₃) (hx0 : a * x0 + s₂ * x1 + s₃ * x2 = μ * x0)
    (hx1 : s₂ * x0 - k₂ * x1 = μ * x1) (hx2 : s₃ * x0 - k₃ * x2 = μ * x2)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) (hμ : μ = -k₂ ∨ μ = -k₃) : False := by
  rcases hμ with rfl | rfl
  · have e0 : x0 = 0 := by
      have : s₂ * x0 = 0 := by linarith
      simpa [hs₂] using this
    have e2 : x2 = 0 := by
      have : (k₂ - k₃) * x2 = 0 := by rw [e0] at hx2; linarith
      simpa [sub_ne_zero.2 hk] using this
    have e1 : x1 = 0 := by
      have : s₂ * x1 = 0 := by rw [e0, e2] at hx0; linarith
      simpa [hs₂] using this
    rw [e0, e1, e2] at hx; norm_num at hx
  · have e0 : x0 = 0 := by
      have : s₃ * x0 = 0 := by linarith
      simpa [hs₃] using this
    have e1 : x1 = 0 := by
      have : (k₃ - k₂) * x1 = 0 := by rw [e0] at hx1; linarith
      simpa [sub_ne_zero.2 hk.symm] using this
    have e2 : x2 = 0 := by
      have : s₃ * x2 = 0 := by rw [e0, e1] at hx0; linarith
      simpa [hs₃] using this
    rw [e0, e1, e2] at hx; norm_num at hx

-- Away from `-k₂` and `-k₃`, the `μ` of a unit solution solves the secular equation
-- `a + s₂² / (μ + k₂) + s₃² / (μ + k₃) = μ`.
private theorem alg_secular {a s₂ s₃ k₂ k₃ μ x0 x1 x2 : ℝ}
    (hx0 : a * x0 + s₂ * x1 + s₃ * x2 = μ * x0) (hx1 : s₂ * x0 - k₂ * x1 = μ * x1)
    (hx2 : s₃ * x0 - k₃ * x2 = μ * x2) (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1)
    (h₂ : μ + k₂ ≠ 0) (h₃ : μ + k₃ ≠ 0) : a + s₂ ^ 2 / (μ + k₂) + s₃ ^ 2 / (μ + k₃) = μ := by
  have e1 : x1 = s₂ * x0 / (μ + k₂) := by field_simp; linarith
  have e2 : x2 = s₃ * x0 / (μ + k₃) := by field_simp; linarith
  have hx0' : x0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at e1 e2
    rw [h0, e1, e2] at hx; norm_num at hx
  rw [e1, e2] at hx0
  have : (a + s₂ ^ 2 / (μ + k₂) + s₃ ^ 2 / (μ + k₃)) * x0 = μ * x0 := by
    rw [← hx0]; field_simp
  exact mul_right_cancel₀ hx0' this

-- The secular function minus `μ` is strictly decreasing on each interval between `-k₂` and
-- `-k₃`, so two of its roots on the same side of both are equal.
private theorem alg_same_side {a s₂ s₃ k₂ k₃ μ ν : ℝ}
    (hμ : a + s₂ ^ 2 / (μ + k₂) + s₃ ^ 2 / (μ + k₃) = μ)
    (hν : a + s₂ ^ 2 / (ν + k₂) + s₃ ^ 2 / (ν + k₃) = ν)
    (h₂ : 0 < (μ + k₂) * (ν + k₂)) (h₃ : 0 < (μ + k₃) * (ν + k₃)) : μ = ν := by
  have hμ₂ : μ + k₂ ≠ 0 := fun h => by simp [h] at h₂
  have hν₂ : ν + k₂ ≠ 0 := fun h => by simp [h] at h₂
  have hμ₃ : μ + k₃ ≠ 0 := fun h => by simp [h] at h₃
  have hν₃ : ν + k₃ ≠ 0 := fun h => by simp [h] at h₃
  set d := 1 + s₂ ^ 2 / ((μ + k₂) * (ν + k₂)) + s₃ ^ 2 / ((μ + k₃) * (ν + k₃)) with hd
  have key : (μ - ν) * d = 0 := by
    have h : μ - ν =
        s₂ ^ 2 / (μ + k₂) - s₂ ^ 2 / (ν + k₂) + (s₃ ^ 2 / (μ + k₃) - s₃ ^ 2 / (ν + k₃)) := by
      linarith
    have e : (μ - ν) * d = (μ - ν) -
        (s₂ ^ 2 / (μ + k₂) - s₂ ^ 2 / (ν + k₂) + (s₃ ^ 2 / (μ + k₃) - s₃ ^ 2 / (ν + k₃))) := by
      rw [hd]
      field_simp
      ring
    rw [e, ← h, sub_self]
  have hpos : 0 < d := by
    have := div_nonneg (sq_nonneg s₂) h₂.le
    have := div_nonneg (sq_nonneg s₃) h₃.le
    linarith
  have := (mul_eq_zero.1 key).resolve_right hpos.ne'
  linarith

-- At `μ = -k₂`, the first coordinate of a solution is `0`.
private theorem alg_first_eq_zero {s₂ k₂ μ x0 x1 : ℝ} (hs₂ : s₂ ≠ 0)
    (hx1 : s₂ * x0 - k₂ * x1 = μ * x1) (hμ : μ = -k₂) : x0 = 0 := by
  subst hμ
  have : s₂ * x0 = 0 := by linarith
  simpa [hs₂] using this

-- With `k₂ ≠ k₃`, the first coordinate of a unit solution is not `0`.
private theorem alg_first_ne_zero {a s₂ s₃ k₂ k₃ μ x0 x1 x2 : ℝ} (hs₂ : s₂ ≠ 0)
    (hs₃ : s₃ ≠ 0) (hk : k₂ ≠ k₃) (hx0 : a * x0 + s₂ * x1 + s₃ * x2 = μ * x0)
    (hx1 : s₂ * x0 - k₂ * x1 = μ * x1) (hx2 : s₃ * x0 - k₃ * x2 = μ * x2)
    (hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1) : x0 ≠ 0 := by
  intro h0
  rw [h0] at hx0 hx1 hx2
  by_cases hμ : μ = -k₂
  · have e2 : x2 = 0 := by
      have : (k₃ - k₂) * x2 = 0 := by rw [hμ] at hx2; linarith
      simpa [sub_ne_zero.2 hk.symm] using this
    have e1 : x1 = 0 := by
      have : s₂ * x1 = 0 := by rw [e2] at hx0; linarith
      simpa [hs₂] using this
    rw [h0, e1, e2] at hx; norm_num at hx
  · have e1 : x1 = 0 := by
      have : (μ + k₂) * x1 = 0 := by linarith
      simpa [show μ + k₂ ≠ 0 from fun h => hμ (by linarith)] using this
    have e2 : x2 = 0 := by
      have : s₃ * x2 = 0 := by rw [e1] at hx0; linarith
      simpa [hs₃] using this
    rw [h0, e1, e2] at hx; norm_num at hx

-- Three numbers `a < b < c`, none equal to `P₁ < P₂`, no two of which lie on the same side of
-- both `P₁` and `P₂`, are separated by them: `a < P₁ < b < P₂ < c`.
private theorem regions_two {P₁ P₂ a b c : ℝ} (hP : P₁ < P₂) (hab : a < b) (hbc : b < c)
    (ha₁ : a ≠ P₁) (ha₂ : a ≠ P₂) (hb₁ : b ≠ P₁) (hb₂ : b ≠ P₂) (hc₁ : c ≠ P₁) (hc₂ : c ≠ P₂)
    (same : ∀ x y, x < y → (x = a ∨ x = b) → (y = b ∨ y = c) →
      0 < (x - P₁) * (y - P₁) → 0 < (x - P₂) * (y - P₂) → False) :
    a < P₁ ∧ P₁ < b ∧ b < P₂ ∧ P₂ < c := by
  have pos {x y P : ℝ} (hx : P < x) (hy : P < y) : 0 < (x - P) * (y - P) :=
    mul_pos (sub_pos.2 hx) (sub_pos.2 hy)
  have neg {x y P : ℝ} (hx : x < P) (hy : y < P) : 0 < (x - P) * (y - P) :=
    mul_pos_of_neg_of_neg (sub_neg.2 hx) (sub_neg.2 hy)
  have hb1 : P₁ < b := by
    by_contra h
    have h' : b < P₁ := lt_of_le_of_ne (not_lt.1 h) hb₁
    exact same a b hab (Or.inl rfl) (Or.inl rfl) (neg (hab.trans h') h')
      (neg (hab.trans (h'.trans hP)) (h'.trans hP))
  have hb2 : b < P₂ := by
    by_contra h
    have h' : P₂ < b := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hb₂)
    exact same b c hbc (Or.inr rfl) (Or.inr rfl) (pos (hP.trans h') (hP.trans (h'.trans hbc)))
      (pos h' (h'.trans hbc))
  have ha1 : a < P₁ := by
    by_contra h
    have h' : P₁ < a := lt_of_le_of_ne (not_lt.1 h) (Ne.symm ha₁)
    rcases lt_or_gt_of_ne ha₂ with h2 | h2
    · exact same a b hab (Or.inl rfl) (Or.inl rfl) (pos h' hb1) (neg h2 hb2)
    · exact absurd (h2.trans hab) (not_lt.2 hb2.le)
  have hc2 : P₂ < c := by
    by_contra h
    have h' : c < P₂ := lt_of_le_of_ne (not_lt.1 h) hc₂
    rcases lt_or_gt_of_ne hc₁ with h1 | h1
    · exact absurd (hb1.trans hbc) (not_lt.2 h1.le)
    · exact same b c hbc (Or.inr rfl) (Or.inr rfl) (pos hb1 h1) (neg hb2 h')
  exact ⟨ha1, hb1, hb2, hc2⟩

-- Three numbers `a < b < c`, no two of which, both different from `P`, lie on the same side of
-- `P`, have `b = P`.
private theorem regions_one {P a b c : ℝ} (hab : a < b) (hbc : b < c)
    (same : ∀ x y, x < y → (x = a ∨ x = b) → (y = b ∨ y = c) → x ≠ P → y ≠ P →
      0 < (x - P) * (y - P) → False) :
    a < P ∧ b = P ∧ P < c := by
  have hb : b = P := by
    by_contra hbP
    rcases lt_or_gt_of_ne hbP with h | h
    · exact same a b hab (Or.inl rfl) (Or.inl rfl) (hab.trans h).ne hbP
        (mul_pos_of_neg_of_neg (sub_neg.2 (hab.trans h)) (sub_neg.2 h))
    · exact same b c hbc (Or.inr rfl) (Or.inr rfl) hbP (h.trans hbc).ne'
        (mul_pos (sub_pos.2 h) (sub_pos.2 (h.trans hbc)))
  exact ⟨hb ▸ hab, hb, hb ▸ hbc⟩

/-! ### The symmetrized rate matrix and its spectrum

With `rᵢ = √Vᵢ`, the rate matrix is `T S T⁻¹` for `T = diag (r₁, r₂, r₃)` and the symmetric
matrix `S` with entries `-Lᵢⱼ / (rᵢ rⱼ)`, where `L` is the symmetric clearance matrix
`!![CL + Q₂ + Q₃, -Q₂, -Q₃; -Q₂, Q₂, 0; -Q₃, 0, Q₃]`. -/

-- The symmetrized rate matrix `S`.
private noncomputable def symMat (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(p.CL + p.Q₂ + p.Q₃) / (√p.V₁ * √p.V₁), p.Q₂ / (√p.V₁ * √p.V₂),
      p.Q₃ / (√p.V₁ * √p.V₃);
    p.Q₂ / (√p.V₁ * √p.V₂), -p.Q₂ / (√p.V₂ * √p.V₂), 0;
    p.Q₃ / (√p.V₁ * √p.V₃), 0, -p.Q₃ / (√p.V₃ * √p.V₃)]

-- The scaling `T = diag (√V₁, √V₂, √V₃)` and its inverse.
private noncomputable def sqrtVol (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![√p.V₁, √p.V₂, √p.V₃]

private noncomputable def sqrtVolInv (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![(√p.V₁)⁻¹, (√p.V₂)⁻¹, (√p.V₃)⁻¹]

private theorem symMat_isHermitian (p : Params) : (symMat p).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [symMat]

section Conjugation

variable {p : Params}

private theorem sqrtVol_mul_inv (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃) :
    sqrtVol p * sqrtVolInv p = 1 := by
  have h₁ : √p.V₁ ≠ 0 := (Real.sqrt_pos.2 hV₁).ne'
  have h₂ : √p.V₂ ≠ 0 := (Real.sqrt_pos.2 hV₂).ne'
  have h₃ : √p.V₃ ≠ 0 := (Real.sqrt_pos.2 hV₃).ne'
  rw [sqrtVol, sqrtVolInv, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [h₁, h₂, h₃]

private theorem rateMatrix_eq_conj (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃) :
    rateMatrix p = sqrtVol p * symMat p * sqrtVolInv p := by
  have h₁ : 0 < √p.V₁ := Real.sqrt_pos.2 hV₁
  have h₂ : 0 < √p.V₂ := Real.sqrt_pos.2 hV₂
  have h₃ : 0 < √p.V₃ := Real.sqrt_pos.2 hV₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rateMatrix, symMat, sqrtVol, sqrtVolInv, diagonal_mul, mul_diagonal] <;>
    field_simp <;>
    simp only [Real.sq_sqrt hV₁.le, Real.sq_sqrt hV₂.le, Real.sq_sqrt hV₃.le, mul_comm]

-- The `(0, 0)` entry of `exp (t M)` is that of `exp (t S)`.
private theorem exp_rateMatrix_apply (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃)
    (t : ℝ) : NormedSpace.exp (t • rateMatrix p) 0 0 = NormedSpace.exp (t • symMat p) 0 0 := by
  have hmul := sqrtVol_mul_inv hV₁ hV₂ hV₃
  have hinv : (sqrtVol p)⁻¹ = sqrtVolInv p := Matrix.inv_eq_right_inv hmul
  have hunit : IsUnit (sqrtVol p) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact Matrix.isUnit_det_of_right_inverse hmul
  have hconj : t • rateMatrix p = sqrtVol p * (t • symMat p) * (sqrtVol p)⁻¹ := by
    rw [rateMatrix_eq_conj hV₁ hV₂ hV₃, hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.exp_conj _ _ hunit, hinv]
  have h₁ : √p.V₁ ≠ 0 := (Real.sqrt_pos.2 hV₁).ne'
  simp only [sqrtVol, sqrtVolInv, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero]
  field_simp

end Conjugation

section Spectral

variable (p : Params)

-- The eigenvalues and the orthonormal eigenvectors of `S`.
private noncomputable abbrev eigval : Fin 3 → ℝ := (symMat_isHermitian p).eigenvalues

private noncomputable abbrev eigvec (j : Fin 3) : Fin 3 → ℝ :=
  ⇑((symMat_isHermitian p).eigenvectorBasis j)

private theorem mulVec_eigvec (j : Fin 3) : symMat p *ᵥ eigvec p j = eigval p j • eigvec p j :=
  (symMat_isHermitian p).mulVec_eigenvectorBasis j

-- The eigenvectors are orthonormal (the columns of the orthogonal matrix).
private theorem eigvec_orthonormal (i j : Fin 3) :
    ∑ k, eigvec p i k * eigvec p j k = if i = j then 1 else 0 := by
  have h := congrFun (congrFun
    (Unitary.coe_star_mul_self (symMat_isHermitian p).eigenvectorUnitary) i) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [IsHermitian.eigenvectorUnitary_apply] using h

-- The first coordinates of the eigenvectors have squares summing to `1` (a row of the
-- orthogonal matrix).
private theorem sum_eigvec_zero_sq : ∑ j, eigvec p j 0 ^ 2 = 1 := by
  have h := congrFun (congrFun
    (Unitary.coe_mul_star_self (symMat_isHermitian p).eigenvectorUnitary) 0) 0
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [IsHermitian.eigenvectorUnitary_apply, sq] using h

-- The spectral decomposition of the `(0, 0)` entry of `exp (t S)`.
private theorem exp_symMat_apply (t : ℝ) :
    NormedSpace.exp (t • symMat p) 0 0 = ∑ j, eigvec p j 0 ^ 2 * Real.exp (t * eigval p j) := by
  rw [(symMat_isHermitian p).exp_smul_eq_cfc t, (symMat_isHermitian p).cfc_eq,
    IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, Function.comp_apply,
    IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id, id]
  ring

private theorem symMat_mulVec (x : Fin 3 → ℝ) :
    (symMat p *ᵥ x) 0 = -(p.CL + p.Q₂ + p.Q₃) / (√p.V₁ * √p.V₁) * x 0 +
        p.Q₂ / (√p.V₁ * √p.V₂) * x 1 + p.Q₃ / (√p.V₁ * √p.V₃) * x 2 ∧
      (symMat p *ᵥ x) 1 = p.Q₂ / (√p.V₁ * √p.V₂) * x 0 - p.Q₂ / (√p.V₂ * √p.V₂) * x 1 ∧
      (symMat p *ᵥ x) 2 = p.Q₃ / (√p.V₁ * √p.V₃) * x 0 - p.Q₃ / (√p.V₃ * √p.V₃) * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [symMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

-- The eigenvector equations, with `a`, `s₂`, `s₃`, `k₂`, `k₃` the entries of `S`.
private theorem eigvec_eqs (j : Fin 3) :
    -(p.CL + p.Q₂ + p.Q₃) / (√p.V₁ * √p.V₁) * eigvec p j 0 +
        p.Q₂ / (√p.V₁ * √p.V₂) * eigvec p j 1 + p.Q₃ / (√p.V₁ * √p.V₃) * eigvec p j 2 =
        eigval p j * eigvec p j 0 ∧
      p.Q₂ / (√p.V₁ * √p.V₂) * eigvec p j 0 - p.Q₂ / (√p.V₂ * √p.V₂) * eigvec p j 1 =
        eigval p j * eigvec p j 1 ∧
      p.Q₃ / (√p.V₁ * √p.V₃) * eigvec p j 0 - p.Q₃ / (√p.V₃ * √p.V₃) * eigvec p j 2 =
        eigval p j * eigvec p j 2 := by
  have h := mulVec_eigvec p j
  obtain ⟨e0, e1, e2⟩ := symMat_mulVec p (eigvec p j)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rw [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  exact ⟨e0 ▸ h0, e1 ▸ h1, e2 ▸ h2⟩

private theorem eigvec_norm (j : Fin 3) :
    eigvec p j 0 ^ 2 + eigvec p j 1 ^ 2 + eigvec p j 2 ^ 2 = 1 := by
  have h := eigvec_orthonormal p j j
  simp only [Fin.sum_univ_three, ite_true] at h
  linear_combination h

private theorem eigvec_orth {i j : Fin 3} (hij : i ≠ j) :
    eigvec p i 0 * eigvec p j 0 + eigvec p i 1 * eigvec p j 1 + eigvec p i 2 * eigvec p j 2 =
      0 := by
  have h := eigvec_orthonormal p i j
  simpa only [Fin.sum_univ_three, hij, ite_false] using h

end Spectral

section Bolus

variable {p : Params}

private theorem charpoly_rateMatrix (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃) :
    (rateMatrix p).charpoly = ∏ j, (X - C (eigval p j)) := by
  have hmul := sqrtVol_mul_inv hV₁ hV₂ hV₃
  have hmul' : sqrtVolInv p * sqrtVol p = 1 := mul_eq_one_comm.1 hmul
  let u : (Matrix (Fin 3) (Fin 3) ℝ)ˣ := ⟨sqrtVol p, sqrtVolInv p, hmul, hmul'⟩
  have hinv : ((u : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = sqrtVolInv p := Matrix.inv_eq_right_inv hmul
  have h := Matrix.charpoly_units_conj u (symMat p)
  rw [hinv] at h
  change (sqrtVol p * symMat p * sqrtVolInv p).charpoly = _ at h
  rw [rateMatrix_eq_conj hV₁ hV₂ hV₃, h, (symMat_isHermitian p).charpoly_eq]
  simp

-- The spectral part of the bolus response: the sorted negatives `lam₁ > lam₂ > lam₃ > 0` of the
-- eigenvalues, their interlacing with the exit rates, and the weights of `exp (t M) 0 0`.
private theorem spectral_bolus (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃)
    (hQ₂ : 0 < p.Q₂) (hQ₃ : 0 < p.Q₃) (hCL : 0 < p.CL) :
    ∃ lam₁ lam₂ lam₃ w₁ w₂ w₃ : ℝ,
      0 < lam₃ ∧ lam₃ < lam₂ ∧ lam₂ < lam₁ ∧
      (rateMatrix p).charpoly = (X + C lam₁) * (X + C lam₂) * (X + C lam₃) ∧
      spectrum ℝ (rateMatrix p) = {-lam₁, -lam₂, -lam₃} ∧
      lam₃ < min (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ∧ min (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ≤ lam₂ ∧
      lam₂ ≤ max (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ∧ max (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) < lam₁ ∧
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      (p.Q₂ / p.V₂ ≠ p.Q₃ / p.V₃ → min (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) < lam₂ ∧
        lam₂ < max (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃) ∧
      (p.Q₂ / p.V₂ = p.Q₃ / p.V₃ → lam₂ = p.Q₂ / p.V₂ ∧ w₂ = 0) ∧
      ∀ t, NormedSpace.exp (t • rateMatrix p) 0 0 =
        w₁ * Real.exp (-lam₁ * t) + w₂ * Real.exp (-lam₂ * t) + w₃ * Real.exp (-lam₃ * t) := by
  have hr₁ : 0 < √p.V₁ := Real.sqrt_pos.2 hV₁
  have hr₂ : 0 < √p.V₂ := Real.sqrt_pos.2 hV₂
  have hr₃ : 0 < √p.V₃ := Real.sqrt_pos.2 hV₃
  have e₂ : √p.V₂ * √p.V₂ = p.V₂ := Real.mul_self_sqrt hV₂.le
  have e₃ : √p.V₃ * √p.V₃ = p.V₃ := Real.mul_self_sqrt hV₃.le
  have hs₂ : p.Q₂ / (√p.V₁ * √p.V₂) ≠ 0 := by positivity
  have hs₃ : p.Q₃ / (√p.V₁ * √p.V₃) ≠ 0 := by positivity
  set k₂ := p.Q₂ / (√p.V₂ * √p.V₂) with hk₂def
  set k₃ := p.Q₃ / (√p.V₃ * √p.V₃) with hk₃def
  have hk₂ : k₂ = p.Q₂ / p.V₂ := by rw [hk₂def, e₂]
  have hk₃ : k₃ = p.Q₃ / p.V₃ := by rw [hk₃def, e₃]
  rw [← hk₂, ← hk₃]
  have E := fun j => eigvec_eqs p j
  have N := fun j => eigvec_norm p j
  have neg : ∀ j, eigval p j < 0 := fun j =>
    alg_neg hr₁ hr₂ hr₃ hQ₂ hQ₃ hCL (E j).1 (E j).2.1 (E j).2.2 (N j)
  -- the eigenvalues are distinct, as each eigenspace of `S` is a line
  have inj : Function.Injective (eigval p) := by
    intro i j hij
    by_contra hne
    exact alg_not_orthogonal hs₂ hs₃ (E i).1 (E i).2.1 (hij ▸ (E j).1) (hij ▸ (E j).2.1)
      (N i) (N j) (eigvec_orth p hne)
  have sec : ∀ j, eigval p j + k₂ ≠ 0 → eigval p j + k₃ ≠ 0 →
      -(p.CL + p.Q₂ + p.Q₃) / (√p.V₁ * √p.V₁) + (p.Q₂ / (√p.V₁ * √p.V₂)) ^ 2 / (eigval p j + k₂) +
        (p.Q₃ / (√p.V₁ * √p.V₃)) ^ 2 / (eigval p j + k₃) = eigval p j := fun j h₂ h₃ =>
    alg_secular (E j).1 (E j).2.1 (E j).2.2 (N j) h₂ h₃
  have same : ∀ i j, 0 < (eigval p i + k₂) * (eigval p j + k₂) →
      0 < (eigval p i + k₃) * (eigval p j + k₃) → eigval p i = eigval p j := by
    intro i j h₂ h₃
    have hi₂ : eigval p i + k₂ ≠ 0 := fun h => by simp [h] at h₂
    have hj₂ : eigval p j + k₂ ≠ 0 := fun h => by simp [h] at h₂
    have hi₃ : eigval p i + k₃ ≠ 0 := fun h => by simp [h] at h₃
    have hj₃ : eigval p j + k₃ ≠ 0 := fun h => by simp [h] at h₃
    exact alg_same_side (sec i hi₂ hi₃) (sec j hj₂ hj₃) h₂ h₃
  -- sort the eigenvalues
  set σ := Tuple.sort (eigval p)
  have hsm : StrictMono (eigval p ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective (inj.comp σ.injective)
  have h01 : eigval p (σ 0) < eigval p (σ 1) := hsm (by decide)
  have h12 : eigval p (σ 1) < eigval p (σ 2) := hsm (by decide)
  have sameAB : ∀ x y, x < y → (x = eigval p (σ 0) ∨ x = eigval p (σ 1)) →
      (y = eigval p (σ 1) ∨ y = eigval p (σ 2)) → 0 < (x - -k₂) * (y - -k₂) →
      0 < (x - -k₃) * (y - -k₃) → False := by
    intro x y hxy hx hy h₂ h₃
    simp only [sub_neg_eq_add] at h₂ h₃
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact absurd (same _ _ h₂ h₃) hxy.ne
  have hsum : ∀ f : Fin 3 → ℝ, ∑ j, f j = f (σ 0) + f (σ 1) + f (σ 2) := by
    intro f
    rw [← Equiv.sum_comp σ f, Fin.sum_univ_three]
  have hprod : ∀ f : Fin 3 → ℝ[X], ∏ j, f j = f (σ 0) * f (σ 1) * f (σ 2) := by
    intro f
    rw [← Equiv.prod_comp σ f, Fin.prod_univ_three]
  have hchar : (rateMatrix p).charpoly =
      (X + C (-eigval p (σ 0))) * (X + C (-eigval p (σ 1))) * (X + C (-eigval p (σ 2))) := by
    rw [charpoly_rateMatrix hV₁ hV₂ hV₃, hprod]
    simp only [C_neg, sub_eq_add_neg]
  refine ⟨-eigval p (σ 0), -eigval p (σ 1), -eigval p (σ 2), eigvec p (σ 0) 0 ^ 2,
    eigvec p (σ 1) 0 ^ 2, eigvec p (σ 2) 0 ^ 2, by linarith [neg (σ 2)], by linarith, by linarith,
    hchar, ?_, ?_⟩
  · ext r
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
    simp only [IsRoot.def, eval_mul, eval_add, eval_X, eval_C, mul_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((h | h) | h)
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    · rintro (h | h | h)
      · left; left; linarith
      · left; right; linarith
      · right; linarith
  have hw : eigvec p (σ 0) 0 ^ 2 + eigvec p (σ 1) 0 ^ 2 + eigvec p (σ 2) 0 ^ 2 = 1 := by
    rw [← hsum (fun j => eigvec p j 0 ^ 2)]; exact sum_eigvec_zero_sq p
  have hexp : ∀ t, NormedSpace.exp (t • rateMatrix p) 0 0 =
      eigvec p (σ 0) 0 ^ 2 * Real.exp (-(-eigval p (σ 0)) * t) +
        eigvec p (σ 1) 0 ^ 2 * Real.exp (-(-eigval p (σ 1)) * t) +
        eigvec p (σ 2) 0 ^ 2 * Real.exp (-(-eigval p (σ 2)) * t) := by
    intro t
    rw [exp_rateMatrix_apply hV₁ hV₂ hV₃, exp_symMat_apply,
      hsum (fun j => eigvec p j 0 ^ 2 * Real.exp (t * eigval p j))]
    simp only [neg_neg, mul_comm t]
  by_cases hk : k₂ = k₃
  · -- equal exit rates: the middle eigenvalue is `-k₂`, and its eigenvector has first
    -- coordinate `0`
    obtain ⟨ha, hb, hc⟩ := regions_one (P := -k₂) h01 h12 (fun x y hxy hx hy _ _ h => by
      refine sameAB x y hxy hx hy h ?_
      rw [← hk]; exact h)
    have hw2 : eigvec p (σ 1) 0 = 0 := alg_first_eq_zero hs₂ (E (σ 1)).2.1 hb
    rw [← hk, min_self, max_self]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by positivity, by positivity,
      by positivity, hw, fun h => absurd rfl h, fun _ => ⟨by linarith, by rw [hw2]; ring⟩, hexp⟩
  · -- distinct exit rates: no eigenvalue is `-k₂` or `-k₃`, they lie on the three sides, and
    -- every eigenvector has nonzero first coordinate
    have notpole : ∀ j, eigval p j ≠ -k₂ ∧ eigval p j ≠ -k₃ := fun j =>
      ⟨fun h => alg_not_pole hs₂ hs₃ hk (E j).1 (E j).2.1 (E j).2.2 (N j) (Or.inl h),
        fun h => alg_not_pole hs₂ hs₃ hk (E j).1 (E j).2.1 (E j).2.2 (N j) (Or.inr h)⟩
    have hpos : ∀ j, 0 < eigvec p j 0 ^ 2 := fun j => by
      have := alg_first_ne_zero hs₂ hs₃ hk (E j).1 (E j).2.1 (E j).2.2 (N j)
      positivity
    have hint : -eigval p (σ 2) < min k₂ k₃ ∧ min k₂ k₃ < -eigval p (σ 1) ∧
        -eigval p (σ 1) < max k₂ k₃ ∧ max k₂ k₃ < -eigval p (σ 0) := by
      rcases lt_or_gt_of_ne hk with hlt | hlt
      · obtain ⟨h1, h2, h3, h4⟩ := regions_two (P₁ := -k₃) (P₂ := -k₂) (by linarith) h01 h12
          (notpole _).2 (notpole _).1 (notpole _).2 (notpole _).1 (notpole _).2 (notpole _).1
          (fun x y hxy hx hy h₃ h₂ => sameAB x y hxy hx hy h₂ h₃)
        rw [min_eq_left hlt.le, max_eq_right hlt.le]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨h1, h2, h3, h4⟩ := regions_two (P₁ := -k₂) (P₂ := -k₃) (by linarith) h01 h12
          (notpole _).1 (notpole _).2 (notpole _).1 (notpole _).2 (notpole _).1 (notpole _).2
          sameAB
        rw [min_eq_right hlt.le, max_eq_left hlt.le]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨hint.1, hint.2.1.le, hint.2.2.1.le, hint.2.2.2, by positivity, by positivity,
      by positivity, hw, fun _ => ⟨hint.2.1, hint.2.2.1, hpos _, hpos _, hpos _⟩,
      fun h => absurd h hk, hexp⟩

end Bolus

/-! ### Solutions of the amount equations -/

section Solutions

variable {p : Params}

-- The right-hand side `M A + u e₁` in the clearance form of the amount equations.
private theorem rateMatrix_mulVec_add (u A₁ A₂ A₃ : ℝ) :
    rateMatrix p *ᵥ ![A₁, A₂, A₃] + u • Pi.single 0 1 =
      ![u - p.CL * (A₁ / p.V₁) - p.Q₂ * (A₁ / p.V₁ - A₂ / p.V₂) - p.Q₃ * (A₁ / p.V₁ - A₃ / p.V₃),
        p.Q₂ * (A₁ / p.V₁ - A₂ / p.V₂), p.Q₃ * (A₁ / p.V₁ - A₃ / p.V₃)] := by
  funext i
  fin_cases i <;> simp [rateMatrix] <;> ring

-- The amount equations are the linear system `A' = M A + u e₁` for the vector of amounts.
private theorem isSolution_iff_vec (u A₁ A₂ A₃ : ℝ → ℝ) :
    IsSolution p u A₁ A₂ A₃ ↔ ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ ![A₁ s, A₂ s, A₃ s])
        (rateMatrix p *ᵥ ![A₁ t, A₂ t, A₃ t] + u t • Pi.single 0 1) (Ici 0) t := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [rateMatrix_mulVec_add, hasDerivWithinAt_pi, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ]
  simp

-- `M` is a Metzler matrix: its off-diagonal entries are nonnegative.
private theorem rateMatrix_offDiag_nonneg (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃)
    (hQ₂ : 0 ≤ p.Q₂) (hQ₃ : 0 ≤ p.Q₃) : ∀ i j, i ≠ j → 0 ≤ rateMatrix p i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [rateMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val,
      cons_val_fin_one, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue] <;>
    positivity

-- The columns of `M` sum to `-k₁₀`, `0` and `0`.
private theorem rateMatrix_colSum :
    ∑ i, rateMatrix p i 0 = -(p.CL / p.V₁) ∧ ∑ i, rateMatrix p i 1 = 0 ∧
      ∑ i, rateMatrix p i 2 = 0 := by
  refine ⟨?_, by simp [rateMatrix, Fin.sum_univ_three], by simp [rateMatrix, Fin.sum_univ_three]⟩
  simp [rateMatrix, Fin.sum_univ_three]
  ring

-- A solution whose input is integrable on `[0, t]` is a Carathéodory solution there, so it is
-- given at `t` by the matrix variation-of-constants formula.
private theorem IsSolution.duhamel {u A₁ A₂ A₃ : ℝ → ℝ} (h : IsSolution p u A₁ A₂ A₃) {t : ℝ}
    (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    ![A₁ t, A₂ t, A₃ t] = NormedSpace.exp (t • rateMatrix p) *ᵥ ![A₁ 0, A₂ 0, A₃ 0] +
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • rateMatrix p) *ᵥ (u s • Pi.single 0 1) := by
  have hv := (isSolution_iff_vec u A₁ A₂ A₃).1 h
  set x : ℝ → Fin 3 → ℝ := fun s ↦ ![A₁ s, A₂ s, A₃ s]
  set B : ℝ →L[ℝ] Fin 3 → ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)
  have hBr : ∀ r, B r = r • (Pi.single 0 1 : Fin 3 → ℝ) := fun r ↦ rfl
  have hxc : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun s ↦ matrixOperator (rateMatrix p) (x s) + B (u s))
      volume 0 t :=
    (((matrixOperator (rateMatrix p)).continuous.comp_continuousOn hxc).intervalIntegrable_of_Icc
      ht).add ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (B.integrable_comp hu))
  have hsol : MathlibExt.Analysis.ODE.Caratheodory.IsSolution (matrixOperator (rateMatrix p)) B 0
      t u (x 0) x := by
    rw [MathlibExt.Analysis.ODE.Caratheodory.isSolution_iff_integral ht hu]
    refine ⟨hint, fun s hs ↦ ?_⟩
    have hsub : uIcc 0 s ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.1, uIcc_of_le ht]
      exact Icc_subset_Icc_right hs.2
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hxc.mono (Icc_subset_Icc_right hs.2)) (fun r hr ↦ ?_) (hint.mono_set hsub)]
    · abel
    · have := (hv r hr.1.le).mono (Ioi_subset_Ici hr.1.le)
      rwa [matrixOperator_apply, hBr]
  have hvoc := MathlibExt.Analysis.ODE.Caratheodory.isSolution_variationOfConstants
    (A := matrixOperator (rateMatrix p)) (B := B) (x₀ := x 0) ht hu
  rw [show ![A₁ t, A₂ t, A₃ t] = x t from rfl,
    MathlibExt.Analysis.ODE.Caratheodory.IsSolution.eqOn ht hu hsol hvoc ⟨ht, le_rfl⟩,
    MathlibExt.Analysis.ODE.Caratheodory.variationOfConstants]
  simp only [exp_matrixOperator_apply, sub_zero, hBr]
  rfl

-- Existence of a solution with continuous input and any initial amounts.
private theorem exists_isSolution {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) (a₁ a₂ a₃ : ℝ) :
    ∃ A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ ∧ A₁ 0 = a₁ ∧ A₂ 0 = a₂ ∧ A₃ 0 = a₃ := by
  have hb : Continuous (fun t ↦ u (max t 0) • (Pi.single 0 1 : Fin 3 → ℝ)) :=
    (hu.comp_continuous (continuous_id.max continuous_const)
      (fun t ↦ mem_Ici.2 (le_max_right t 0))).smul continuous_const
  obtain ⟨x, hx0, -, hxd, -⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants
      (matrixOperator (rateMatrix p)) _ 0 ![a₁, a₂, a₃] hb
  have hx : (fun s ↦ ![x s 0, x s 1, x s 2]) = x := by
    funext s i
    fin_cases i <;> rfl
  refine ⟨fun s ↦ x s 0, fun s ↦ x s 1, fun s ↦ x s 2, ?_, by simp [hx0], by simp [hx0],
    by simp [hx0]⟩
  rw [isSolution_iff_vec]
  intro t ht
  rw [hx]
  have hxt : ![x t 0, x t 1, x t 2] = x t := congrFun hx t
  rw [hxt]
  have := (hxd t).hasDerivWithinAt (s := Ici 0)
  rwa [matrixOperator_apply, max_eq_left ht] at this

-- Uniqueness: two solutions with the same input and initial amounts differ by a solution of
-- `D' = M D` from `0`, which is `0`.
private theorem IsSolution.eqOn {u A₁ A₂ A₃ B₁ B₂ B₃ : ℝ → ℝ}
    (hA : IsSolution p u A₁ A₂ A₃) (hB : IsSolution p u B₁ B₂ B₃) (h₁ : A₁ 0 = B₁ 0)
    (h₂ : A₂ 0 = B₂ 0) (h₃ : A₃ 0 = B₃ 0) {t : ℝ} (ht : 0 ≤ t) :
    A₁ t = B₁ t ∧ A₂ t = B₂ t ∧ A₃ t = B₃ t := by
  have hvA := (isSolution_iff_vec u A₁ A₂ A₃).1 hA
  have hvB := (isSolution_iff_vec u B₁ B₂ B₃).1 hB
  set D : ℝ → Fin 3 → ℝ := fun s ↦ ![A₁ s, A₂ s, A₃ s] - ![B₁ s, B₂ s, B₃ s] with hD
  have hd : ∀ s, 0 ≤ s →
      HasDerivWithinAt D (matrixOperator (rateMatrix p) (D s) + 0) (Ici s) s := by
    intro s hs
    convert ((hvA s hs).sub (hvB s hs)).mono (Ici_subset_Ici.2 hs) using 1
    rw [matrixOperator_apply, hD, Matrix.mulVec_sub]
    abel
  have hDc : ContinuousOn D (Ici 0) := fun s hs ↦ ((hvA s hs).sub (hvB s hs)).continuousWithinAt
  have hD0 : D 0 = 0 := by simp [hD, h₁, h₂, h₃]
  have e := MathlibExt.Analysis.ODE.ForwardLinear.forward_duhamel_eqOn
    (matrixOperator (rateMatrix p)) (b := fun _ ↦ 0) continuousOn_const 0 hD0 hDc hd ht
  simp only [map_zero, intervalIntegral.integral_zero, add_zero] at e
  have e' : ![A₁ t, A₂ t, A₃ t] = ![B₁ t, B₂ t, B₃ t] := sub_eq_zero.1 e
  exact ⟨congrFun e' 0, congrFun e' 1, congrFun e' 2⟩

-- A nonnegative input of a solution is integrable on every `[0, t]`: with `L` the continuous
-- rest of `A₁'` and `|L| ≤ K` on `[0, t]`, `A₁ + K s` has the nonnegative derivative
-- `u - L + K`.
private theorem IsSolution.integrableOn_input {u A₁ A₂ A₃ : ℝ → ℝ}
    (h : IsSolution p u A₁ A₂ A₃) (hu0 : ∀ t, 0 ≤ t → 0 ≤ u t) {t : ℝ} :
    IntegrableOn u (Icc 0 t) := by
  set L : ℝ → ℝ := fun s ↦ p.CL * (A₁ s / p.V₁) + p.Q₂ * (A₁ s / p.V₁ - A₂ s / p.V₂) +
    p.Q₃ * (A₁ s / p.V₁ - A₃ s / p.V₃) with hL
  have hc : ∀ {f : ℝ → ℝ}, (∀ s, 0 ≤ s → ContinuousWithinAt f (Ici 0) s) →
      ContinuousOn f (Icc 0 t) := fun hf s hs ↦ (hf s hs.1).mono Icc_subset_Ici_self
  have hA₁ := hc fun s hs ↦ (h s hs).1.continuousWithinAt
  have hA₂ := hc fun s hs ↦ (h s hs).2.1.continuousWithinAt
  have hA₃ := hc fun s hs ↦ (h s hs).2.2.continuousWithinAt
  have hLc : ContinuousOn L (Icc 0 t) :=
    ((hA₁.div_const _).const_smul p.CL |>.add
      (((hA₁.div_const _).sub (hA₂.div_const _)).const_smul p.Q₂)).add
      (((hA₁.div_const _).sub (hA₃.div_const _)).const_smul p.Q₃)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hLc
  have hg : IntegrableOn (fun s ↦ u s - L s + K) (Ioc 0 t) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun s ↦ A₁ s + K * s)
      (hA₁.add (continuousOn_const.mul continuousOn_id)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have h1 := (h s hs.1.le).1.hasDerivAt (Ici_mem_nhds hs.1)
      convert h1.fun_add ((hasDerivAt_id' s).const_mul K) using 1
      simp only [hL]
      ring
    · have hKs := hK s (Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at hKs
      linarith [hu0 s hs.1.le, le_abs_self (L s)]
  have hLi : IntegrableOn L (Ioc 0 t) := (hLc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hu : IntegrableOn u (Ioc 0 t) :=
    ((hg.add hLi).sub (integrableOn_const (C := K) measure_Ioc_lt_top.ne)).congr_fun
      (fun s _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Ioc
  exact (integrableOn_Icc_iff_integrableOn_Ioc eNorm_ne_top).2 hu

-- The coordinates of an interval integral of coordinatewise nonnegative vectors are nonnegative.
private theorem intervalIntegral_apply_nonneg {f : ℝ → Fin 3 → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ f s i) (i : Fin 3) : 0 ≤ (∫ s in (0 : ℝ)..t, f s) i := by
  by_cases hi : IntervalIntegrable f volume 0 t
  · have h := (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply] at h
    rw [← h]
    exact intervalIntegral.integral_nonneg ht fun s hs ↦ hf s hs i
  · rw [intervalIntegral.integral_undef hi]
    simp

-- Nonnegativity, from the variation-of-constants formula: `exp (t M)` is nonnegative for the
-- Metzler matrix `M`.
private theorem IsSolution.nonneg (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂) (hV₃ : 0 < p.V₃)
    (hQ₂ : 0 ≤ p.Q₂) (hQ₃ : 0 ≤ p.Q₃) {u A₁ A₂ A₃ : ℝ → ℝ}
    (hu0 : ∀ t, 0 ≤ t → 0 ≤ u t) (h : IsSolution p u A₁ A₂ A₃) (h₁ : 0 ≤ A₁ 0)
    (h₂ : 0 ≤ A₂ 0) (h₃ : 0 ≤ A₃ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ A₁ t ∧ 0 ≤ A₂ t ∧ 0 ≤ A₃ t := by
  have hM := rateMatrix_offDiag_nonneg hV₁ hV₂ hV₃ hQ₂ hQ₃
  have hexp : ∀ r : ℝ, 0 ≤ r → ∀ i j, 0 ≤ NormedSpace.exp (r • rateMatrix p) i j := by
    intro r hr i j
    have h := ProbabilityTheory.ctmcTransition_nonneg_of_offDiag_nonneg hM hr i j
    rw [ProbabilityTheory.ctmcTransition] at h
    exact h
  have hx₀ : ∀ k, 0 ≤ ![A₁ 0, A₂ 0, A₃ 0] k := by
    intro k
    fin_cases k
    · exact h₁
    · exact h₂
    · exact h₃
  have he₀ : ∀ s, 0 ≤ s → ∀ k, 0 ≤ (u s • (Pi.single 0 1 : Fin 3 → ℝ)) k := fun s hs k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hu0 s hs) (by by_cases hk : k = 0 <;> simp [hk])
  have key : ∀ i, 0 ≤ ![A₁ t, A₂ t, A₃ t] i := by
    intro i
    rw [h.duhamel ht (h.integrableOn_input hu0), Pi.add_apply]
    exact add_nonneg (dotProduct_nonneg_of_nonneg (fun j ↦ hexp t ht i j) hx₀)
      (intervalIntegral_apply_nonneg ht (fun s hs k ↦ dotProduct_nonneg_of_nonneg
        (fun j ↦ hexp (t - s) (by linarith [hs.2]) k j) (he₀ s hs.1)) i)
  exact ⟨key 0, key 1, key 2⟩

-- Mass balance.
private theorem IsSolution.massBalance {u A₁ A₂ A₃ : ℝ → ℝ} (h : IsSolution p u A₁ A₂ A₃)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (fun s ↦ A₁ s + A₂ s + A₃ s)
      (u t - p.CL * (A₁ t / p.V₁)) (Ici 0) t := by
  obtain ⟨h₁, h₂, h₃⟩ := h t ht
  convert (h₁.add h₂).add h₃ using 1
  ring

-- Bolus solution through the matrix exponential.
private theorem IsSolution.bolus {A₁ A₂ A₃ : ℝ → ℝ} (h : IsSolution p (fun _ ↦ 0) A₁ A₂ A₃)
    {D : ℝ} (h₁ : A₁ 0 = D) (h₂ : A₂ 0 = 0) (h₃ : A₃ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    A₁ t = NormedSpace.exp (t • rateMatrix p) 0 0 * D := by
  have e := congrFun (h.duhamel ht integrableOn_zero) 0
  simp only [zero_smul, Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero, h₁, h₂, h₃]
    at e
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using e

-- Relaxation driven by a function continuous on `t ≥ 0`, differentiated within `t ≥ 0`.
private theorem hasDerivWithinAt_relaxation_Ici {α β z₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (relaxation α (fun s ↦ β * f s) z₀)
      (β * f t - α * relaxation α (fun s ↦ β * f s) z₀ t) (Ici 0) t := by
  set g : ℝ → ℝ := fun s ↦ f (max s 0) with hgdef
  have hg : Continuous g :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun s ↦ mem_Ici.2 (le_max_right s 0))
  have heq : EqOn (relaxation α (fun s ↦ β * g s) z₀) (relaxation α (fun s ↦ β * f s) z₀)
      (Ici 0) := by
    intro s hs
    simp only [relaxation]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (mem_Ici.1 hs)] at hr
    simp [g, max_eq_left hr.1]
  have hd := hasDerivAt_relaxation (α := α) (P := fun s ↦ β * g s) z₀
    (fun a b ↦ (hg.const_mul β).intervalIntegrable a b) (hg.const_mul β).continuousAt (t := t)
  have h := (hd.hasDerivWithinAt (s := Ici 0)).congr (fun s hs ↦ (heq hs).symm) (heq ht).symm
  convert h using 1
  rw [heq ht]
  simp [g, max_eq_left ht]

-- Such a relaxation is continuous on `t ≥ 0`.
private theorem continuousOn_relaxation_Ici {α β z₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (relaxation α (fun s ↦ β * f s) z₀) (Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_relaxation_Ici hf ht).continuousWithinAt

-- The effect-site concentration solves the lag equation within `t ≥ 0`.
private theorem effectConc_hasDerivWithinAt {ke0 Ce0 : ℝ} {Cp : ℝ → ℝ}
    (hCp : ContinuousOn Cp (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (effectConc ke0 Ce0 Cp) (ke0 * (Cp t - effectConc ke0 Ce0 Cp t))
      (Ici 0) t := by
  have h := hasDerivWithinAt_relaxation_Ici (α := ke0) (β := ke0) (z₀ := Ce0) hCp ht
  have e : effectConc ke0 Ce0 Cp = relaxation ke0 (fun s ↦ ke0 * Cp s) Ce0 := rfl
  rw [e]
  convert h using 1
  ring

-- Every solution of the lag equation within `t ≥ 0` is the effect-site concentration from its
-- initial value, by `eq_effectConc_of_ode` applied to `C_e - C_e(0) e^{-k_e0 t}`.
private theorem eq_effectConc_of_hasDerivWithinAt {ke0 : ℝ} {Cp Ce : ℝ → ℝ}
    (hCp : ContinuousOn Cp (Ici 0))
    (hCe : ∀ t, 0 ≤ t → HasDerivWithinAt Ce (ke0 * (Cp t - Ce t)) (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : Ce t = effectConc ke0 (Ce 0) Cp t := by
  set D : ℝ → ℝ := fun s ↦ Ce s - Ce 0 * exp (-ke0 * s) with hDdef
  have hD : ∀ s, 0 < s → HasDerivAt D (ke0 * (Cp s - D s)) s := by
    intro s hs
    have h1 := (hCe s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have h2 : HasDerivAt (fun s ↦ Ce 0 * exp (-ke0 * s)) (Ce 0 * (exp (-ke0 * s) * -ke0)) s := by
      have := (((hasDerivAt_id s).const_mul (-ke0)).exp).const_mul (Ce 0)
      simpa using this
    convert h1.sub h2 using 1
    simp only [D]
    ring
  have hCec : ContinuousOn Ce (Ici 0) := fun s hs ↦ (hCe s hs).continuousWithinAt
  have hDc : ContinuousOn D (Ici 0) := hCec.sub (Continuous.continuousOn (by fun_prop))
  have hD0 : D 0 = 0 := by simp [D]
  have hInt : ∀ T, 0 ≤ T → IntervalIntegrable Cp volume 0 T := fun T hT ↦
    (hCp.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable
  have h := eq_effectConc_of_ode hInt hDc hD0 Set.countable_empty (fun s hs _ ↦ hD s hs) ht
  have e : effectConc ke0 (Ce 0) Cp t = Ce 0 * exp (-ke0 * t) + effectConc ke0 0 Cp t := by
    simp [effectConc, relaxation]
  simp only [D] at h
  rw [e]
  linarith

-- From an empty effect site, the effect-site concentration is the convolution of `C_p` with
-- `k_e0 e^{-k_e0 t}`.
private theorem effectConc_zero_eq_integral (ke0 : ℝ) (Cp : ℝ → ℝ) (t : ℝ) :
    effectConc ke0 0 Cp t = ∫ s in (0 : ℝ)..t, ke0 * exp (-ke0 * (t - s)) * Cp s := by
  simp only [effectConc, relaxation, zero_mul, zero_add]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

end Solutions

/-! ### Target-controlled infusion and the equilibration half-time -/

section Targets

variable {p : Params}

-- The amounts `(V₁ c, A₂, A₃)`, with the peripheral amounts of `tciRate`, solve the amount
-- equations with input `tciRate`.
private theorem tci_isSolution (hV₁ : p.V₁ ≠ 0) {c c' : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t) (a₂ a₃ : ℝ) :
    IsSolution p (tciRate p c c' a₂ a₃) (fun t ↦ p.V₁ * c t)
      (relaxation (p.Q₂ / p.V₂) (fun s ↦ p.Q₂ * c s) a₂)
      (relaxation (p.Q₃ / p.V₃) (fun s ↦ p.Q₃ * c s) a₃) := by
  have hcc : ContinuousOn c (Ici 0) := fun t ht ↦ (hc t ht).continuousWithinAt
  intro t ht
  have hV : p.V₁ * c t / p.V₁ = c t := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · convert (hc t ht).const_mul p.V₁ using 1
    rw [hV, tciRate]
    ring
  · convert hasDerivWithinAt_relaxation_Ici (α := p.Q₂ / p.V₂) (β := p.Q₂) (z₀ := a₂) hcc ht
      using 1
    rw [hV]
    ring
  · convert hasDerivWithinAt_relaxation_Ici (α := p.Q₃ / p.V₃) (β := p.Q₃) (z₀ := a₃) hcc ht
      using 1
    rw [hV]
    ring

-- `tciRate` is continuous on `t ≥ 0` for a target with a continuous derivative.
private theorem continuousOn_tciRate {c c' : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t) (hc' : ContinuousOn c' (Ici 0))
    (a₂ a₃ : ℝ) : ContinuousOn (tciRate p c c' a₂ a₃) (Ici 0) := by
  have hcc : ContinuousOn c (Ici 0) := fun t ht ↦ (hc t ht).continuousWithinAt
  have h₂ := continuousOn_relaxation_Ici (α := p.Q₂ / p.V₂) (β := p.Q₂) (z₀ := a₂) hcc
  have h₃ := continuousOn_relaxation_Ici (α := p.Q₃ / p.V₃) (β := p.Q₃) (z₀ := a₃) hcc
  unfold tciRate
  exact (((hc'.const_smul p.V₁).add (hcc.const_smul p.CL)).add
    ((hcc.sub (h₂.div_const _)).const_smul p.Q₂)).add ((hcc.sub (h₃.div_const _)).const_smul p.Q₃)

-- Every solution with input `tciRate` from `(V₁ c(0), a₂, a₃)` has plasma concentration `c`.
private theorem tci_follows (hV₁ : p.V₁ ≠ 0) {c c' : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t) {a₂ a₃ : ℝ} {A₁ A₂ A₃ : ℝ → ℝ}
    (h : IsSolution p (tciRate p c c' a₂ a₃) A₁ A₂ A₃)
    (h₁ : A₁ 0 = p.V₁ * c 0) (h₂ : A₂ 0 = a₂) (h₃ : A₃ 0 = a₃) {t : ℝ} (ht : 0 ≤ t) :
    A₁ t / p.V₁ = c t := by
  have e := (h.eqOn (tci_isSolution hV₁ hc a₂ a₃) h₁ (by simp [h₂, relaxation])
    (by simp [h₃, relaxation]) ht).1
  rw [e]
  field_simp

-- An input whose solution has plasma concentration `c` is `tciRate`: the peripheral amounts are
-- then those of `tciRate`, and the central equation gives the input.
private theorem tci_unique (hV₁ : p.V₁ ≠ 0) (hV₂ : p.V₂ ≠ 0) (hV₃ : p.V₃ ≠ 0) {c c' : ℝ → ℝ}
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t) {a₂ a₃ : ℝ} {u B₁ B₂ B₃ : ℝ → ℝ}
    (h : IsSolution p u B₁ B₂ B₃) (h₂ : B₂ 0 = a₂) (h₃ : B₃ 0 = a₃)
    (hB : ∀ t, 0 ≤ t → B₁ t / p.V₁ = c t) {t : ℝ} (ht : 0 ≤ t) :
    u t = tciRate p c c' a₂ a₃ t := by
  have hcc : ContinuousOn c (Ici 0) := fun t ht ↦ (hc t ht).continuousWithinAt
  have hB₁ : ∀ s, 0 ≤ s → B₁ s = p.V₁ * c s := fun s hs ↦ by
    rw [← hB s hs]; field_simp
  -- the peripheral amounts are determined by the central concentration
  have hper : ∀ (Q V a : ℝ) (B : ℝ → ℝ), V ≠ 0 → B 0 = a →
      (∀ s, 0 ≤ s → HasDerivWithinAt B (Q * (B₁ s / p.V₁ - B s / V)) (Ici 0) s) →
      ∀ s, 0 ≤ s → B s = relaxation (Q / V) (fun r ↦ Q * c r) a s := by
    intro Q V a B hV hB0 hBd s hs
    have hD : ∀ r, 0 ≤ r →
        HasDerivWithinAt (fun r ↦ B r - relaxation (Q / V) (fun r ↦ Q * c r) a r)
          (-(Q / V) * (B r - relaxation (Q / V) (fun r ↦ Q * c r) a r)) (Ici 0) r := by
      intro r hr
      convert (hBd r hr).sub
        (hasDerivWithinAt_relaxation_Ici (α := Q / V) (β := Q) (z₀ := a) hcc hr) using 1
      rw [hB r hr]
      field_simp
      ring
    have hDc : ContinuousOn (fun r ↦ B r - relaxation (Q / V) (fun r ↦ Q * c r) a r) (Ici 0) :=
      fun r hr ↦ (hD r hr).continuousWithinAt
    have := MathlibExt.Analysis.ODE.ForwardLinear.forward_duhamel_eqOn
      ((-(Q / V)) • ContinuousLinearMap.id ℝ ℝ) (b := fun _ ↦ (0 : ℝ)) continuousOn_const 0
      (by simp [hB0, relaxation]) hDc
      (fun r hr ↦ by simpa using (hD r hr).mono (Ici_subset_Ici.2 hr)) hs
    simp only [map_zero, intervalIntegral.integral_zero, add_zero] at this
    linarith
  have e₂ := hper p.Q₂ p.V₂ a₂ B₂ hV₂ h₂ (fun s hs ↦ (h s hs).2.1) t ht
  have e₃ := hper p.Q₃ p.V₃ a₃ B₃ hV₃ h₃ (fun s hs ↦ (h s hs).2.2) t ht
  -- the central derivative is `V₁ c'`
  have hd₁ : HasDerivWithinAt B₁ (p.V₁ * c' t) (Ici 0) t :=
    ((hc t ht).const_mul p.V₁).congr (fun s hs ↦ hB₁ s hs) (hB₁ t ht)
  have huniq := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ (h t ht).1 hd₁
  rw [hB t ht, e₂, e₃] at huniq
  rw [tciRate]
  linarith

-- The effect-site concentration for a constant plasma concentration.
private theorem effectConc_const {ke0 : ℝ} (hk : ke0 ≠ 0) (c Ce0 t : ℝ) :
    effectConc ke0 Ce0 (fun _ ↦ c) t = c + (Ce0 - c) * exp (-ke0 * t) := by
  have e : effectConc ke0 Ce0 (fun _ ↦ c) t = amount ke0 (ke0 * c) Ce0 t := rfl
  rw [e, amount_eq_of_ne_zero hk, mul_div_cancel_left₀ c hk]

-- Its gap to the plasma concentration is the bolus amount `amount k_e0 0 (c - C_e0)`, so it
-- halves over `log 2 / k_e0` by `amount_bolus_add_halfLife`.
private theorem effectConc_const_halving {ke0 : ℝ} (hk : ke0 ≠ 0) (c Ce0 t : ℝ) :
    c - effectConc ke0 Ce0 (fun _ ↦ c) (t + Real.log 2 / ke0) =
      (c - effectConc ke0 Ce0 (fun _ ↦ c) t) / 2 := by
  have e : ∀ s, c - effectConc ke0 Ce0 (fun _ ↦ c) s = amount ke0 0 (c - Ce0) s := fun s ↦ by
    rw [effectConc_const hk, amount_bolus]
    ring
  rw [e, e, ← amount_bolus_add_halfLife hk]
  rfl

-- A longer half-time gives a lower effect-site concentration after a step from `0`.
private theorem effectConc_lt_of_halfTime_lt {τ τ' c t : ℝ} (hτ : 0 < τ) (hττ' : τ < τ')
    (hc : 0 < c) (ht : 0 < t) :
    effectConc (Real.log 2 / τ') 0 (fun _ ↦ c) t <
      effectConc (Real.log 2 / τ) 0 (fun _ ↦ c) t := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ' : 0 < τ' := hτ.trans hττ'
  rw [effectConc_const (by positivity), effectConc_const (by positivity)]
  have hk : Real.log 2 / τ' < Real.log 2 / τ := div_lt_div_of_pos_left hlog hτ hττ'
  have : exp (-(Real.log 2 / τ) * t) < exp (-(Real.log 2 / τ') * t) :=
    exp_lt_exp.2 (by nlinarith)
  nlinarith

end Targets

/-! ### The model's statement -/

/-- **Solutions, bolus decay and infusion rates of the three-compartment effect-site model.**
Let the volumes and clearances `V₁, V₂, V₃, Q₂, Q₃, CL` (`Params`) and the equilibration rate `k_e0`
be positive. For a solution `(A₁, A₂, A₃)` of the amount equations with input `u` (`IsSolution`),
write `C_p = A₁ / V₁` for the plasma concentration and `C_e = effectConc k_e0 C_e0 C_p` for the
effect-site concentration that starts at `C_e0`; `M` is the rate matrix (`rateMatrix`),
`e₁ = Pi.single 0 1`, and derivatives are taken within `t ≥ 0`. Then:

1. `(A₁, A₂, A₃)` solves the amount equations exactly when `A = ![A₁, A₂, A₃]` solves
    `A' = M A + u e₁` at every `t ≥ 0`; the off-diagonal entries of `M` are nonnegative and its
    columns sum to `-CL / V₁`, `0` and `0`. For every input `u` continuous on `t ≥ 0` and all
    initial amounts there is a solution, and two solutions with the same input and the same
    initial amounts agree for `t ≥ 0`. Every solution has `(A₁ + A₂ + A₃)' = u - CL C₁` at every
    `t ≥ 0`. If `u` is nonnegative on `t ≥ 0` and the initial amounts are nonnegative, then
    `A₁, A₂, A₃ ≥ 0` for `t ≥ 0`, and for `C_e0 ≥ 0` also `C_e ≥ 0` there and, for `EC50 > 0`,
    `γ > 0` and `Emax ≥ 0`, the drug effect `response E0 Emax EC50 γ (C_e t)` lies between `E0`
    and `E0 + Emax`.
2. For every solution and every `C_e0`, `C_e` starts at `C_e0` and solves
    `C_e' = k_e0 (C_p - C_e)` at every `t ≥ 0`, and every function that starts at `C_e0` and
    solves this equation at every `t ≥ 0` equals `C_e` for `t ≥ 0`. For every function `C_p`
    and every `t`, `effectConc k_e0 0 C_p t = ∫ s in 0..t, k_e0 * exp (-k_e0 * (t - s)) * C_p s`.
3. There are `λ₁ > λ₂ > λ₃ > 0` and `w₁, w₂, w₃ ≥ 0` with `w₁ + w₂ + w₃ = 1` such that the
    characteristic polynomial of `M` is `(X + λ₁) (X + λ₂) (X + λ₃)`, the real spectrum of `M`
    is `{-λ₁, -λ₂, -λ₃}`, and every solution with `u = 0` and initial amounts `(D, 0, 0)` (a
    bolus `D`) has `C_p(t) = c₁ e^{-λ₁ t} + c₂ e^{-λ₂ t} + c₃ e^{-λ₃ t}` with
    `cⱼ = (D / V₁) wⱼ` for `t ≥ 0`. With the peripheral exit rates `k₂₁ = Q₂ / V₂` and
    `k₃₁ = Q₃ / V₃`, `λ₃ < min k₂₁ k₃₁ ≤ λ₂ ≤ max k₂₁ k₃₁ < λ₁`; if `k₂₁ ≠ k₃₁`, the middle
    inequalities are strict and `w₁, w₂, w₃ > 0`, and if `k₂₁ = k₃₁`, then `λ₂ = k₂₁` and
    `w₂ = 0`.
4. For a constant plasma concentration `c` (the function `fun _ ↦ c`) and every `C_e0` and `t`,
    `C_e(t) = c + (C_e0 - c) e^{-k_e0 t}` and `c - C_e(t + log 2 / k_e0) = (c - C_e(t)) / 2`:
    the gap to equilibrium halves over each equilibration half-time `log 2 / k_e0`. For
    half-times `0 < τ < τ'`, a constant plasma concentration `c > 0` and `t > 0`, the
    effect-site concentration with rate `log 2 / τ'` from `0` is below the one with rate
    `log 2 / τ` from `0`; in particular, for the half-times `10`, `5` and `5 / 2`, the
    effect-site concentrations with rates `log 2 / 10`, `log 2 / 5` and `log 2 / (5 / 2)`
    increase in this order.
5. Let a plasma target `c` have derivative `c'` at every `t ≥ 0`, with `c'` continuous on
    `t ≥ 0`, and let `a₂`, `a₃` be peripheral amounts. Then `tciRate p c c' a₂ a₃` is
    continuous on `t ≥ 0`; with it as input, a solution from the initial amounts
    `(V₁ c(0), a₂, a₃)` exists and every such solution has `C_p = c` for `t ≥ 0`; every input
    `u` with a solution from initial peripheral amounts `a₂`, `a₃` that has `C_p = c` for
    `t ≥ 0` equals `tciRate p c c' a₂ a₃` for `t ≥ 0`; and an input that is continuous and
    nonnegative on `t ≥ 0`, with such a solution, exists exactly when `tciRate p c c' a₂ a₃` is
    nonnegative on `t ≥ 0`. Likewise, let an effect-site target `e` have derivative `e'`, and
    `e'` derivative `e''`, at every `t ≥ 0`, with `e''` continuous on `t ≥ 0`, and let
    `u_e = tciRate p (e + e' / k_e0) (e' + e'' / k_e0) a₂ a₃`. With input `u_e`, a solution
    from the initial amounts `(V₁ (e(0) + e'(0) / k_e0), a₂, a₃)` exists and every such
    solution has `effectConc k_e0 (e 0) C_p = e` for `t ≥ 0`; every input `u` with a solution
    from initial peripheral amounts `a₂`, `a₃` that has `effectConc k_e0 (e 0) C_p = e` for
    `t ≥ 0` equals `u_e` for `t ≥ 0`; and an input that is continuous and nonnegative on
    `t ≥ 0`, with such a solution, exists exactly when `u_e` is nonnegative on `t ≥ 0`.

Source: M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and
pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558: section
"Compartmental Modelling" and Fig. 2 for the model and for pharmacokinetic models that compute
the infusion rates achieving a target concentration in plasma or at the effect site, and section
"Pharmacodynamics (PD)" for the sigmoid `E_max` model of the effect-site concentration
(subsection "PD Modelling") and for the plasma–effect-site equilibration half-times of propofol
(subsection "Cardiovascular System"): `2.5` minutes for the hypnotic effect, and `5` minutes in
young and up to `10` minutes in elderly patients for the haemodynamic effect. The source gives
the model as a diagram (Fig. 2), and these half-times and target-controlled infusion in words;
the mathematics of the five items is not in it and follows from the model. -/
theorem three_compartment_effect_site {p : Params} (hV₁ : 0 < p.V₁) (hV₂ : 0 < p.V₂)
    (hV₃ : 0 < p.V₃) (hQ₂ : 0 < p.Q₂) (hQ₃ : 0 < p.Q₃) (hCL : 0 < p.CL) {ke0 : ℝ}
    (hke0 : 0 < ke0) :
    -- 1. linearity, coupling, existence and uniqueness, mass balance and nonnegativity
    (∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ ↔ ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ ![A₁ s, A₂ s, A₃ s])
        (rateMatrix p *ᵥ ![A₁ t, A₂ t, A₃ t] + u t • Pi.single 0 1) (Ici 0) t) ∧
    (∀ i j, i ≠ j → 0 ≤ rateMatrix p i j) ∧
    (∑ i, rateMatrix p i 0 = -(p.CL / p.V₁) ∧ ∑ i, rateMatrix p i 1 = 0 ∧
      ∑ i, rateMatrix p i 2 = 0) ∧
    (∀ u : ℝ → ℝ, ContinuousOn u (Ici 0) → ∀ a₁ a₂ a₃ : ℝ, ∃ A₁ A₂ A₃ : ℝ → ℝ,
      IsSolution p u A₁ A₂ A₃ ∧ A₁ 0 = a₁ ∧ A₂ 0 = a₂ ∧ A₃ 0 = a₃) ∧
    (∀ u A₁ A₂ A₃ B₁ B₂ B₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ →
      IsSolution p u B₁ B₂ B₃ → A₁ 0 = B₁ 0 → A₂ 0 = B₂ 0 → A₃ 0 = B₃ 0 →
      ∀ t, 0 ≤ t → A₁ t = B₁ t ∧ A₂ t = B₂ t ∧ A₃ t = B₃ t) ∧
    (∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ → ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ A₁ s + A₂ s + A₃ s) (u t - p.CL * (A₁ t / p.V₁)) (Ici 0) t) ∧
    (∀ u A₁ A₂ A₃ : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ u t) →
      IsSolution p u A₁ A₂ A₃ → 0 ≤ A₁ 0 → 0 ≤ A₂ 0 → 0 ≤ A₃ 0 → ∀ t, 0 ≤ t →
      (0 ≤ A₁ t ∧ 0 ≤ A₂ t ∧ 0 ≤ A₃ t) ∧
      ∀ Ce0 : ℝ, 0 ≤ Ce0 → 0 ≤ effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁) t ∧
        ∀ E0 Emax EC50 γ : ℝ, 0 < EC50 → 0 < γ → 0 ≤ Emax →
          E0 ≤ response E0 Emax EC50 γ (effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁) t) ∧
          response E0 Emax EC50 γ (effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁) t) ≤ E0 + Emax) ∧
    -- 2. the effect site
    (∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ → ∀ Ce0 : ℝ,
      effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁) 0 = Ce0 ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁))
        (ke0 * (A₁ t / p.V₁ - effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁) t)) (Ici 0) t) ∧
      ∀ Ce : ℝ → ℝ, Ce 0 = Ce0 →
        (∀ t, 0 ≤ t → HasDerivWithinAt Ce (ke0 * (A₁ t / p.V₁ - Ce t)) (Ici 0) t) →
        ∀ t, 0 ≤ t → Ce t = effectConc ke0 Ce0 (fun s ↦ A₁ s / p.V₁) t) ∧
    (∀ (Cp : ℝ → ℝ) (t : ℝ),
      effectConc ke0 0 Cp t = ∫ s in (0 : ℝ)..t, ke0 * exp (-ke0 * (t - s)) * Cp s) ∧
    -- 3. the tri-exponential bolus response
    (∃ lam₁ lam₂ lam₃ w₁ w₂ w₃ : ℝ,
      0 < lam₃ ∧ lam₃ < lam₂ ∧ lam₂ < lam₁ ∧
      (rateMatrix p).charpoly = (X + C lam₁) * (X + C lam₂) * (X + C lam₃) ∧
      spectrum ℝ (rateMatrix p) = {-lam₁, -lam₂, -lam₃} ∧
      lam₃ < min (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ∧ min (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ≤ lam₂ ∧
      lam₂ ≤ max (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ∧ max (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) < lam₁ ∧
      0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      (p.Q₂ / p.V₂ ≠ p.Q₃ / p.V₃ → min (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) < lam₂ ∧
        lam₂ < max (p.Q₂ / p.V₂) (p.Q₃ / p.V₃) ∧ 0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃) ∧
      (p.Q₂ / p.V₂ = p.Q₃ / p.V₃ → lam₂ = p.Q₂ / p.V₂ ∧ w₂ = 0) ∧
      ∀ (D : ℝ) (A₁ A₂ A₃ : ℝ → ℝ), IsSolution p (fun _ ↦ 0) A₁ A₂ A₃ → A₁ 0 = D → A₂ 0 = 0 →
        A₃ 0 = 0 → ∀ t, 0 ≤ t → A₁ t / p.V₁ =
          D / p.V₁ * w₁ * exp (-lam₁ * t) + D / p.V₁ * w₂ * exp (-lam₂ * t) +
            D / p.V₁ * w₃ * exp (-lam₃ * t)) ∧
    -- 4. the equilibration half-time
    (∀ c Ce0 t : ℝ, effectConc ke0 Ce0 (fun _ ↦ c) t = c + (Ce0 - c) * exp (-ke0 * t)) ∧
    (∀ c Ce0 t : ℝ, c - effectConc ke0 Ce0 (fun _ ↦ c) (t + Real.log 2 / ke0) =
      (c - effectConc ke0 Ce0 (fun _ ↦ c) t) / 2) ∧
    (∀ τ τ' c t : ℝ, 0 < τ → τ < τ' → 0 < c → 0 < t →
      effectConc (Real.log 2 / τ') 0 (fun _ ↦ c) t < effectConc (Real.log 2 / τ) 0 (fun _ ↦ c) t) ∧
    (∀ c t : ℝ, 0 < c → 0 < t →
      effectConc (Real.log 2 / 10) 0 (fun _ ↦ c) t < effectConc (Real.log 2 / 5) 0 (fun _ ↦ c) t ∧
      effectConc (Real.log 2 / 5) 0 (fun _ ↦ c) t <
        effectConc (Real.log 2 / (5 / 2)) 0 (fun _ ↦ c) t) ∧
    -- 5. target-controlled infusion
    (∀ c c' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t) →
      ContinuousOn c' (Ici 0) → ∀ a₂ a₃ : ℝ,
      ContinuousOn (tciRate p c c' a₂ a₃) (Ici 0) ∧
      (∃ A₁ A₂ A₃ : ℝ → ℝ, IsSolution p (tciRate p c c' a₂ a₃) A₁ A₂ A₃ ∧
        A₁ 0 = p.V₁ * c 0 ∧ A₂ 0 = a₂ ∧ A₃ 0 = a₃) ∧
      (∀ A₁ A₂ A₃ : ℝ → ℝ, IsSolution p (tciRate p c c' a₂ a₃) A₁ A₂ A₃ →
        A₁ 0 = p.V₁ * c 0 → A₂ 0 = a₂ → A₃ 0 = a₃ → ∀ t, 0 ≤ t → A₁ t / p.V₁ = c t) ∧
      (∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ → A₂ 0 = a₂ → A₃ 0 = a₃ →
        (∀ t, 0 ≤ t → A₁ t / p.V₁ = c t) → ∀ t, 0 ≤ t → u t = tciRate p c c' a₂ a₃ t) ∧
      ((∃ u A₁ A₂ A₃ : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u t) ∧
          IsSolution p u A₁ A₂ A₃ ∧ A₂ 0 = a₂ ∧ A₃ 0 = a₃ ∧ ∀ t, 0 ≤ t → A₁ t / p.V₁ = c t) ↔
        ∀ t, 0 ≤ t → 0 ≤ tciRate p c c' a₂ a₃ t)) ∧
    (∀ e e' e'' : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt e (e' t) (Ici 0) t) →
      (∀ t, 0 ≤ t → HasDerivWithinAt e' (e'' t) (Ici 0) t) → ContinuousOn e'' (Ici 0) →
      ∀ a₂ a₃ : ℝ,
      (∃ A₁ A₂ A₃ : ℝ → ℝ, IsSolution p
          (tciRate p (fun s ↦ e s + e' s / ke0) (fun s ↦ e' s + e'' s / ke0) a₂ a₃) A₁ A₂ A₃ ∧
        A₁ 0 = p.V₁ * (e 0 + e' 0 / ke0) ∧ A₂ 0 = a₂ ∧ A₃ 0 = a₃) ∧
      (∀ A₁ A₂ A₃ : ℝ → ℝ, IsSolution p
          (tciRate p (fun s ↦ e s + e' s / ke0) (fun s ↦ e' s + e'' s / ke0) a₂ a₃) A₁ A₂ A₃ →
        A₁ 0 = p.V₁ * (e 0 + e' 0 / ke0) → A₂ 0 = a₂ → A₃ 0 = a₃ →
        ∀ t, 0 ≤ t → effectConc ke0 (e 0) (fun s ↦ A₁ s / p.V₁) t = e t) ∧
      (∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ → A₂ 0 = a₂ → A₃ 0 = a₃ →
        (∀ t, 0 ≤ t → effectConc ke0 (e 0) (fun s ↦ A₁ s / p.V₁) t = e t) → ∀ t, 0 ≤ t →
        u t = tciRate p (fun s ↦ e s + e' s / ke0) (fun s ↦ e' s + e'' s / ke0) a₂ a₃ t) ∧
      ((∃ u A₁ A₂ A₃ : ℝ → ℝ, ContinuousOn u (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u t) ∧
          IsSolution p u A₁ A₂ A₃ ∧ A₂ 0 = a₂ ∧ A₃ 0 = a₃ ∧
          ∀ t, 0 ≤ t → effectConc ke0 (e 0) (fun s ↦ A₁ s / p.V₁) t = e t) ↔
        ∀ t, 0 ≤ t →
          0 ≤ tciRate p (fun s ↦ e s + e' s / ke0) (fun s ↦ e' s + e'' s / ke0) a₂ a₃ t)) := by
  have hke0' : ke0 ≠ 0 := hke0.ne'
  have hcont : ∀ {u A₁ A₂ A₃ : ℝ → ℝ}, IsSolution p u A₁ A₂ A₃ →
      ContinuousOn (fun s ↦ A₁ s / p.V₁) (Ici 0) := by
    intro u A₁ A₂ A₃ h
    have h1 : ContinuousOn A₁ (Ici 0) := fun s hs ↦ (h s (mem_Ici.1 hs)).1.continuousWithinAt
    exact h1.div_const p.V₁
  obtain ⟨lam₁, lam₂, lam₃, w₁, w₂, w₃, h3, h32, h21, hchar, hspec, hi1, hi2, hi3, hi4, hw1, hw2,
    hw3, hwsum, hne, heq, hexp⟩ := spectral_bolus hV₁ hV₂ hV₃ hQ₂ hQ₃ hCL
  refine ⟨isSolution_iff_vec, rateMatrix_offDiag_nonneg hV₁ hV₂ hV₃ hQ₂.le hQ₃.le,
    rateMatrix_colSum, fun u hu a₁ a₂ a₃ ↦ exists_isSolution hu a₁ a₂ a₃,
    fun u A₁ A₂ A₃ B₁ B₂ B₃ hA hB h₁ h₂ h₃ t ht ↦ hA.eqOn hB h₁ h₂ h₃ ht,
    fun u A₁ A₂ A₃ h t ht ↦ h.massBalance ht, ?_, ?_, effectConc_zero_eq_integral ke0,
    ⟨lam₁, lam₂, lam₃, w₁, w₂, w₃, h3, h32, h21, hchar, hspec, hi1, hi2, hi3, hi4, hw1, hw2, hw3,
      hwsum, hne, heq, fun D A₁ A₂ A₃ h h₁ h₂ h₃ t ht ↦ ?_⟩,
    effectConc_const hke0', effectConc_const_halving hke0',
    fun τ τ' c t hτ hττ' hc ht ↦ effectConc_lt_of_halfTime_lt hτ hττ' hc ht,
    fun c t hc ht ↦ ⟨effectConc_lt_of_halfTime_lt (by norm_num) (by norm_num) hc ht,
      effectConc_lt_of_halfTime_lt (by norm_num) (by norm_num) hc ht⟩, ?_, ?_⟩
  · -- nonnegativity of the amounts, the effect site and the effect
    intro u A₁ A₂ A₃ hu0 h h₁ h₂ h₃ t ht
    have hA := fun s (hs : 0 ≤ s) ↦ h.nonneg hV₁ hV₂ hV₃ hQ₂.le hQ₃.le hu0 h₁ h₂ h₃ hs
    refine ⟨hA t ht, fun Ce0 hCe0 ↦ ?_⟩
    have hnn := effectConc_nonneg hke0 hCe0 ht fun s hs ↦ div_nonneg (hA s hs.1).1 hV₁.le
    exact ⟨hnn, fun E0 Emax EC50 γ hK hγ hE ↦ response_bounds hK hγ hE _ hnn⟩
  · -- the effect site
    intro u A₁ A₂ A₃ h Ce0
    refine ⟨effectConc_zero ke0 Ce0 _, fun t ht ↦ effectConc_hasDerivWithinAt (hcont h) ht,
      fun Ce hCe0 hCe t ht ↦ ?_⟩
    have := eq_effectConc_of_hasDerivWithinAt (hcont h) hCe ht
    rwa [hCe0] at this
  · -- the bolus response
    rw [h.bolus h₁ h₂ h₃ ht, hexp t]
    ring
  · -- target-controlled infusion for a plasma target
    intro c c' hc hc' a₂ a₃
    have hsol := tci_isSolution hV₁.ne' hc a₂ a₃
    have h0₂ : relaxation (p.Q₂ / p.V₂) (fun s ↦ p.Q₂ * c s) a₂ 0 = a₂ := by simp [relaxation]
    have h0₃ : relaxation (p.Q₃ / p.V₃) (fun s ↦ p.Q₃ * c s) a₃ 0 = a₃ := by simp [relaxation]
    have huniq : ∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ → A₂ 0 = a₂ → A₃ 0 = a₃ →
        (∀ t, 0 ≤ t → A₁ t / p.V₁ = c t) → ∀ t, 0 ≤ t → u t = tciRate p c c' a₂ a₃ t :=
      fun u A₁ A₂ A₃ h h₂ h₃ hB t ht ↦ tci_unique hV₁.ne' hV₂.ne' hV₃.ne' hc h h₂ h₃ hB ht
    refine ⟨continuousOn_tciRate hc hc' a₂ a₃, ⟨_, _, _, hsol, rfl, h0₂, h0₃⟩,
      fun A₁ A₂ A₃ h h₁ h₂ h₃ t ht ↦ tci_follows hV₁.ne' hc h h₁ h₂ h₃ ht, huniq,
      ⟨fun ⟨u, A₁, A₂, A₃, _, hu0, h, h₂, h₃, hB⟩ t ht ↦ ?_, fun hnn ↦ ⟨_, _, _, _,
        continuousOn_tciRate hc hc' a₂ a₃, hnn, hsol, h0₂, h0₃,
        fun t ht ↦ tci_follows hV₁.ne' hc hsol rfl h0₂ h0₃ ht⟩⟩⟩
    rw [← huniq u A₁ A₂ A₃ h h₂ h₃ hB t ht]
    exact hu0 t ht
  · -- target-controlled infusion for an effect-site target
    intro e e' e'' he he' he'' a₂ a₃
    set c : ℝ → ℝ := fun s ↦ e s + e' s / ke0 with hcdef
    set c' : ℝ → ℝ := fun s ↦ e' s + e'' s / ke0 with hc'def
    have hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (c' t) (Ici 0) t := fun t ht ↦
      (he t ht).add ((he' t ht).div_const ke0)
    have he'c : ContinuousOn e' (Ici 0) := fun t ht ↦ (he' t (mem_Ici.1 ht)).continuousWithinAt
    have hc' : ContinuousOn c' (Ici 0) := he'c.add (he''.div_const ke0)
    have hsol := tci_isSolution hV₁.ne' hc a₂ a₃
    have h0₂ : relaxation (p.Q₂ / p.V₂) (fun s ↦ p.Q₂ * c s) a₂ 0 = a₂ := by simp [relaxation]
    have h0₃ : relaxation (p.Q₃ / p.V₃) (fun s ↦ p.Q₃ * c s) a₃ 0 = a₃ := by simp [relaxation]
    -- a solution whose plasma concentration follows `c` has the effect site `e`
    have hfollow : ∀ A₁ A₂ A₃ : ℝ → ℝ, IsSolution p (tciRate p c c' a₂ a₃) A₁ A₂ A₃ →
        A₁ 0 = p.V₁ * c 0 → A₂ 0 = a₂ → A₃ 0 = a₃ →
        ∀ t, 0 ≤ t → effectConc ke0 (e 0) (fun s ↦ A₁ s / p.V₁) t = e t := by
      intro A₁ A₂ A₃ h h₁ h₂ h₃ t ht
      have hlag : ∀ s, 0 ≤ s → HasDerivWithinAt e (ke0 * (A₁ s / p.V₁ - e s)) (Ici 0) s := by
        intro s hs
        convert he s hs using 1
        rw [tci_follows hV₁.ne' hc h h₁ h₂ h₃ hs, hcdef]
        field_simp
        ring
      exact (eq_effectConc_of_hasDerivWithinAt (hcont h) hlag ht).symm
    -- an effect site following `e` forces the plasma concentration `c`
    have huniq : ∀ u A₁ A₂ A₃ : ℝ → ℝ, IsSolution p u A₁ A₂ A₃ → A₂ 0 = a₂ → A₃ 0 = a₃ →
        (∀ t, 0 ≤ t → effectConc ke0 (e 0) (fun s ↦ A₁ s / p.V₁) t = e t) →
        ∀ t, 0 ≤ t → u t = tciRate p c c' a₂ a₃ t := by
      intro u A₁ A₂ A₃ h h₂ h₃ hB t ht
      refine tci_unique hV₁.ne' hV₂.ne' hV₃.ne' hc h h₂ h₃ (fun s hs ↦ ?_) ht
      have h1 := effectConc_hasDerivWithinAt (ke0 := ke0) (Ce0 := e 0) (hcont h) hs
      have h2 : HasDerivWithinAt e (ke0 * (A₁ s / p.V₁ - e s)) (Ici 0) s := by
        have := h1.congr (fun r hr ↦ (hB r hr).symm) (hB s hs).symm
        rwa [hB s hs] at this
      have h3 := (uniqueDiffOn_Ici 0 s hs).eq_deriv _ h2 (he s hs)
      have h4 : A₁ s / p.V₁ - e s = e' s / ke0 := by
        rw [eq_div_iff hke0']
        linear_combination h3
      rw [hcdef]
      linarith
    refine ⟨⟨_, _, _, hsol, rfl, h0₂, h0₃⟩, hfollow, huniq,
      ⟨fun ⟨u, A₁, A₂, A₃, _, hu0, h, h₂, h₃, hB⟩ t ht ↦ ?_, fun hnn ↦ ⟨_, _, _, _,
        continuousOn_tciRate hc hc' a₂ a₃, hnn, hsol, h0₂, h0₃, hfollow _ _ _ hsol rfl h0₂ h0₃⟩⟩⟩
    rw [← huniq u A₁ A₂ A₃ h h₂ h₃ hB t ht]
    exact hu0 t ht

end Domains.Biology.Biophysics.ThreeCompartmentEffectSite

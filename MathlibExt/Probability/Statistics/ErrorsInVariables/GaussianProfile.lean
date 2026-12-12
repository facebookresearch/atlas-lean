/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Profiling a Gaussian line through the origin with error in both coordinates

For one observation, `x = g + εₓ` and `y = b * g + εᵧ`, where `εₓ` and `εᵧ` are independent
centered Gaussian errors with known positive variances `u` and `v` (Zhao et al., Assumption 1).
Profiling out `g` in their joint log-likelihood gives a criterion in the slope `b`. The score
centering identity only uses second moments; it does not require Gaussian errors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ErrorsInVariables

/-- For real observations `x, y`, variance parameters `u, v` and slope `b`, this contribution is
`-(y-b*x)²/(2*(u*b²+v))`, with value zero at a zero divisor. It is the profile log-likelihood
up to an additive constant when `x-g` and `y-b*g` are independent centered Gaussian errors with
known positive variances `u` and `v`, and the latent coordinate `g` is profiled out.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), Assumption 1 and §3.1, (3.2),
https://doi.org/10.1214/19-AOS1866. -/
noncomputable def profileLogTerm (x y u v b : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((y - b * x) ^ 2 / (u * b ^ 2 + v))

/-- For real observations `x, y`, variance parameters `u, v` and slope `b`, the profile score
contribution is `(y-b*x)*(u*b*y+v*x)/(u*b²+v)²`. It is zero at a zero divisor and is the
slope derivative of the profiled log-likelihood wherever `u*b²+v ≠ 0`.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), §3.2, displayed score
in (3.5), https://doi.org/10.1214/19-AOS1866. -/
noncomputable def profileScoreTerm (x y u v b : ℝ) : ℝ :=
  (y - b * x) * (u * b * y + v * x) / (u * b ^ 2 + v) ^ 2

/-- For real observations `x, y`, a real slope `b` and positive variances `u, v`, the greatest
value over all real latent coordinates `g` of `-((x-g)²/u+(y-b*g)²/v)/2` is
`-(y-b*x)²/(2*(u*b²+v))`. This algebraic maximum is the profile log-likelihood contribution
when the two coordinate errors are independent centered Gaussians with those known variances.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), §3.1, (3.1)–(3.2),
https://doi.org/10.1214/19-AOS1866. -/
theorem isGreatest_profileLogTerm (x y b : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IsGreatest (Set.range fun g : ℝ => -(1 / 2 : ℝ) * ((x - g) ^ 2 / u + (y - b * g) ^ 2 / v))
      (profileLogTerm x y u v b) := by
  have hd : 0 < u * b ^ 2 + v := by positivity
  have splitAt (g : ℝ) : -(1 / 2 : ℝ) * ((x - g) ^ 2 / u + (y - b * g) ^ 2 / v) =
      profileLogTerm x y u v b - ((u * b ^ 2 + v) * g - (v * x + u * b * y)) ^ 2 /
        (2 * u * v * (u * b ^ 2 + v)) := by
    unfold profileLogTerm
    field_simp [hu.ne', hv.ne', hd.ne']
    ring
  constructor
  · refine ⟨(v * x + u * b * y) / (u * b ^ 2 + v), ?_⟩
    dsimp only
    rw [splitAt, mul_div_cancel₀ _ hd.ne']
    simp
  · rintro _ ⟨g, rfl⟩
    dsimp only
    rw [splitAt]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

/-- For real `x, y, u, v, b` with `u*b²+v ≠ 0`, the slope derivative of the profiled
log-likelihood contribution is the displayed score `(y-b*x)*(u*b*y+v*x)/(u*b²+v)²`.

Sources:
- Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48 (2020), (3.2) and the rational
expression in (3.5); derivative sign derived here, https://doi.org/10.1214/19-AOS1866. -/
theorem hasDerivAt_profileLogTerm (x y u v b : ℝ) (hd : u * b ^ 2 + v ≠ 0) :
    HasDerivAt (profileLogTerm x y u v) (profileScoreTerm x y u v b) b := by
  have hr := ((hasDerivAt_id b).mul_const x).const_sub y
  have hq := (((hasDerivAt_id b).pow 2).const_mul u).add_const v
  apply (((hr.pow 2).fun_div hq hd).const_mul (-(1 / 2 : ℝ))).congr_deriv
  simp [profileScoreTerm, id_eq]
  ring

/-- For square-integrable real observations `X, Y` on a measure space, the profile score
contribution is integrable for all fixed real parameters `u, v, b`, even at a zero divisor.

Sources:
- integrability for the score in Zhao, Wang, Hemani, Bowden & Small, Ann. Statist. 48
(2020), (3.5), derived here by Hölder's inequality, https://doi.org/10.1214/19-AOS1866. -/
theorem integrable_profileScoreTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (u v b : ℝ) :
    Integrable (fun ω => profileScoreTerm (X ω) (Y ω) u v b) μ :=
  ((hY.sub (hX.const_smul b)).integrable_mul
    ((hY.const_smul (u * b)).add (hX.const_smul v))).div_const _

/-- On a probability space let `X, Y` be square-integrable, uncorrelated real observations
with `E[Y] = b*E[X]`. With their actual variances as weights, the expectation of their
profile score contribution at slope `b` vanishes. This includes zero variances under the
convention `a/0 = 0` and does not require Gaussian observations.

Sources:
- moment form derived here from the score in Zhao, Wang, Hemani, Bowden & Small,
Ann. Statist. 48 (2020), (3.5) and Appendix B.2, https://doi.org/10.1214/19-AOS1866. -/
theorem integral_profileScoreTerm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : Ω → ℝ}
    [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (b : ℝ) (hmean : μ[Y] = b * μ[X]) (hcov : cov[X, Y; μ] = 0) :
    ∫ ω, profileScoreTerm (X ω) (Y ω) Var[X; μ] Var[Y; μ] b ∂μ = 0 := by
  let R := Y - b • X
  let S := (Var[X; μ] * b) • Y + Var[Y; μ] • X
  have hR : MemLp R 2 μ := hY.sub (hX.const_smul _)
  have hS : MemLp S 2 μ := (hY.const_smul _).add (hX.const_smul _)
  have hER : μ[R] = 0 := by
    change (∫ ω, Y ω - b * X ω ∂μ) = 0
    rw [integral_sub (hY.integrable one_le_two) ((hX.const_mul b).integrable one_le_two),
      integral_const_mul, hmean, sub_self]
  have hRS : cov[R, S; μ] = 0 := by
    change cov[Y - b • X, (Var[X; μ] * b) • Y + Var[Y; μ] • X; μ] = 0
    rw [covariance_sub_left hY (hX.const_smul _) hS, covariance_smul_left,
      covariance_add_right hY (hY.const_smul _) (hX.const_smul _),
      covariance_add_right hX (hY.const_smul _) (hX.const_smul _)]
    simp only [covariance_smul_right, covariance_self hX.aemeasurable,
      covariance_self hY.aemeasurable, covariance_comm Y X, hcov]
    ring
  rw [covariance_eq_sub hR hS, hER, zero_mul, sub_zero] at hRS
  change (∫ ω, (R * S) ω / (Var[X; μ] * b ^ 2 + Var[Y; μ]) ^ 2 ∂μ) = 0
  rw [integral_div, hRS, zero_div]

end ErrorsInVariables

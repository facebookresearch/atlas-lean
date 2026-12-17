/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moran effect for linear autoregressive populations

Two populations at locations `n = 1, 2` have (log-)abundance deviations following the same
first-order autoregression `xₙ(t+1) = a xₙ(t) + εₙ(t)` with `|a| < 1`, where the environmental
noise vectors `(ε₁(t), ε₂(t))`, `t ∈ ℤ`, are independent and identically distributed across `t`
with mean zero, variances `σ₁², σ₂² > 0` and covariance `c₁₂`. In the stationary regime,
`Var xₙ = σₙ² / (1 - a²)`, `Cov(x₁, x₂) = c₁₂ / (1 - a²)`, and the populations inherit exactly
the correlation of their drivers: `Corr(x₁(t), x₂(t)) = Corr(ε₁(t), ε₂(t))`. When each driver
combines two environmental variables, `εₙ(t) = u αₙ(t) + w βₙ(t)`, the correlation of the
populations includes the cross-covariances of the two variables.

## Main results

* `correlation`: the Pearson correlation coefficient of two real random variables, `0` when one
  of them has variance `0`; Mathlib has no correlation primitive.
* `moran_effect`: the Moran theorem for two stationary first-order autoregressive populations
  with a common coefficient, with the interacting-drivers corollary.

## Implementation notes

Locations are indexed by `Fin 2`. Measurability, square-integrability and the stationary regime
(mean zero, variance and cross-covariance independent of time) are hypotheses of
`moran_effect`; some of them, such as the identical distribution of the noise across times, are
part of the model and are not needed by the proof. The definition and the statement keep the
names, the namespace and the docstrings they had as wanted statements.

The proof is derived here and does not use the moving-average series of the stationary
solution. Noise at different times is uncorrelated, by independence. Iterating the recursion
`k` times writes `Cov(xₙ(t), εₘ(t))` as `aᵏ Cov(xₙ(t - k), εₘ(t))`, and the stationary
variances bound the last covariance uniformly in `k`, through
`|Cov(X, Y)| ≤ (Var X + Var Y) / 2`; as `|a| < 1`, the noise is uncorrelated with the
population at the same time. The recursion then gives `Var xₙ(t+1) = a² Var xₙ(t) + σₙ²` and
`Cov(x₁(t+1), x₂(t+1)) = a² Cov(x₁(t), x₂(t)) + c₁₂`, whose stationary solutions are the stated
variances and covariance, and the factor `1 / (1 - a²)` cancels in the correlation. The
corollary is the bilinearity of covariance applied to `εₙ = u αₙ + w βₙ`.

## References

* L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than its
  top-down and climatic parts: interacting Moran effects on phytoplankton in British seas",
  PLoS Computational Biology 15 (2019), e1006744, https://doi.org/10.1371/journal.pcbi.1006744:
  the Introduction, and Appendix S1 of the S1 Text (p. 1), which states the Moran theorem for a
  first-order autoregression with independent standard normal noise and, in Eqs. (1)–(2), the
  correlation for two interacting drivers. The variance and covariance formulas, the proof and
  the corollary for drivers of any variances are derived here.
* P. A. P. Moran, "The statistical analysis of the Canadian lynx cycle. II. Synchronization and
  meteorology", Australian Journal of Zoology 1 (1953), 291-298, which the statement cites as
  its source; it was not read for this formalization, as its publisher's site did not serve it.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.MoranEffectWanted

open MeasureTheory ProbabilityTheory

-- Mathlib provides `variance` and `covariance` but no correlation primitive, so this is
-- defined here for the Moran statement.
/-- Pearson correlation coefficient of two real random variables,
$\operatorname{Cov}(X, Y) / \sqrt{\operatorname{Var} X \, \operatorname{Var} Y}$, taken to be $0$
when $\operatorname{Var} X \, \operatorname{Var} Y = 0$. -/
noncomputable def correlation {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  cov[X, Y; μ] / Real.sqrt (Var[X; μ] * Var[Y; μ])

-- A covariance is at most the mean of the two variances in absolute value, as the variances of
-- `X + Y` and `X - Y` are nonnegative.
private theorem abs_covariance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ (Var[X; μ] + Var[Y; μ]) / 2 := by
  have h1 := variance_nonneg (X + Y) μ
  have h2 := variance_nonneg (X - Y) μ
  rw [variance_add hX hY] at h1
  rw [variance_sub hX hY] at h2
  rw [abs_le]
  constructor <;> linarith

open Filter Topology in
-- A real number bounded by `|a| ^ k * B` for every `k`, with `|a| < 1`, is zero.
private theorem eq_zero_of_abs_le_pow_mul {c a B : ℝ} (ha : |a| < 1)
    (h : ∀ k : ℕ, |c| ≤ |a| ^ k * B) : c = 0 := by
  have hlim : Tendsto (fun k : ℕ => |a| ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).mul_const B
  exact abs_nonpos_iff.1 (ge_of_tendsto' hlim h)

-- Some hypotheses of the statement belong to the model and are not used by the proof: the
-- identical distribution of the noise across times, the means and measurability of the
-- populations and the noise, and the measurability, means, independence and distribution of the
-- interacting drivers.
set_option linter.unusedVariables false in
/-- **Moran theorem for linear autoregressive populations** (Moran 1953) with the
**interacting-drivers corollary** (Sheppard et al. 2019, Appendix S1). Let
`xₙ(t+1) = a xₙ(t) + εₙ(t)`, `n = 1, 2`, with `|a| < 1`, where the noise vectors
`(ε₁(t), ε₂(t))`, `t ∈ ℤ`, are i.i.d. with mean zero, variances `σₙ² > 0` and covariance
`c₁₂`, and let `x` have mean zero and time-independent variances and cross-covariance (the
stationary regime). Then `Var xₙ = σₙ² / (1 - a²)`, `Cov(x₁, x₂) = c₁₂ / (1 - a²)` and
`Corr(x₁(t), x₂(t)) = Corr(ε₁(t), ε₂(t))`. If moreover each driver is a combination
`εₙ = u αₙ + w βₙ` of mean-zero variables with `(α₁, α₂, β₁, β₂)(t)` i.i.d. over `t`,
then `Var εₙ` expands by covariance bilinearity and `Corr(x₁, x₂)` is the displayed
quotient.

Sources: P. A. P. Moran, Austral. J. Zool. 1 (1953), 291-298; L. W. Sheppard et al., PLoS
Comput. Biol. 15 (2019), e1006744, https://doi.org/10.1371/journal.pcbi.1006744. -/
theorem moran_effect
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x ε : Fin 2 → ℤ → Ω → ℝ)
    (a : ℝ) (σ : Fin 2 → ℝ) (c₁₂ : ℝ)
    (ha : |a| < 1)
    (hσ : ∀ n, 0 < σ n)
    (hx_meas : ∀ n t, Measurable (x n t))
    (hε_meas : ∀ n t, Measurable (ε n t))
    (hx_mem : ∀ n t, MemLp (x n t) 2 μ)
    (hε_mem : ∀ n t, MemLp (ε n t) 2 μ)
    (h_dyn : ∀ n t ω, x n (t + 1) ω = a * x n t ω + ε n t ω)
    (hε_mean : ∀ n t, μ[ε n t] = 0)
    (hε_var : ∀ n t, Var[ε n t; μ] = σ n ^ 2)
    (hε_cov : ∀ t, cov[ε 0 t, ε 1 t; μ] = c₁₂)
    (h_indep : iIndepFun (fun t : ℤ => fun ω n => ε n t ω) μ)
    (h_ident : ∀ s t, IdentDistrib (fun ω n => ε n s ω) (fun ω n => ε n t ω) μ μ)
    (hx_mean : ∀ n t, μ[x n t] = 0)
    (hx_stat_var : ∀ n s t, Var[x n s; μ] = Var[x n t; μ])
    (hx_stat_cov : ∀ s t, cov[x 0 s, x 1 s; μ] = cov[x 0 t, x 1 t; μ]) :
    (∀ n t, Var[x n t; μ] = σ n ^ 2 / (1 - a ^ 2))
    ∧ (∀ t, cov[x 0 t, x 1 t; μ] = c₁₂ / (1 - a ^ 2))
    ∧ (∀ t, correlation (x 0 t) (x 1 t) μ = correlation (ε 0 t) (ε 1 t) μ)
    ∧ (∀ (α β : Fin 2 → ℤ → Ω → ℝ) (u w : ℝ),
      (∀ n t, Measurable (α n t)) →
      (∀ n t, Measurable (β n t)) →
      (∀ n t, MemLp (α n t) 2 μ) →
      (∀ n t, MemLp (β n t) 2 μ) →
      (∀ n t, μ[α n t] = 0) →
      (∀ n t, μ[β n t] = 0) →
      (iIndepFun (fun t : ℤ => fun ω => (fun n => α n t ω, fun n => β n t ω)) μ) →
      (∀ s t, IdentDistrib (fun ω => (fun n => α n s ω, fun n => β n s ω))
        (fun ω => (fun n => α n t ω, fun n => β n t ω)) μ μ) →
      (∀ n t ω, ε n t ω = u * α n t ω + w * β n t ω) →
      (∀ n t, Var[ε n t; μ]
        = u ^ 2 * Var[α n t; μ] + w ^ 2 * Var[β n t; μ]
          + 2 * u * w * cov[α n t, β n t; μ])
      ∧ (∀ t, correlation (x 0 t) (x 1 t) μ
        = (u ^ 2 * cov[α 0 t, α 1 t; μ] + w ^ 2 * cov[β 0 t, β 1 t; μ]
            + u * w * (cov[α 0 t, β 1 t; μ] + cov[β 0 t, α 1 t; μ]))
          / Real.sqrt (Var[ε 0 t; μ] * Var[ε 1 t; μ]))) := by
  -- Noise at different times is uncorrelated.
  have hεε : ∀ n m s t, s ≠ t → cov[ε n s, ε m t; μ] = 0 := by
    intro n m s t hst
    have hind : IndepFun (ε n s) (ε m t) μ :=
      (h_indep.indepFun hst).comp (measurable_pi_apply n) (measurable_pi_apply m)
    exact hind.covariance_eq_zero (hε_mem n s) (hε_mem m t)
  have hdyn : ∀ n t, x n (t + 1) = (fun ω => a * x n t ω) + ε n t :=
    fun n t => funext (h_dyn n t)
  -- Iterating the recursion `k` times.
  have hiter : ∀ n m t (k : ℕ), cov[x n t, ε m t; μ] = a ^ k * cov[x n (t - k), ε m t; μ] := by
    intro n m t k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep :
          x n (t - k) = (fun ω => a * x n (t - (k + 1 : ℕ)) ω) + ε n (t - (k + 1 : ℕ)) := by
        rw [← hdyn]
        congr 1
        push_cast
        ring
      have hne : t - ((k + 1 : ℕ) : ℤ) ≠ t := by omega
      rw [ih, hstep, covariance_add_left ((hx_mem n _).const_mul a) (hε_mem n _) (hε_mem m t),
        covariance_const_mul_left, hεε n m _ t hne]
      ring
  -- The noise is uncorrelated with the populations at the same time.
  have hxε : ∀ n m t, cov[x n t, ε m t; μ] = 0 := by
    intro n m t
    refine eq_zero_of_abs_le_pow_mul ha (B := (Var[x n t; μ] + σ m ^ 2) / 2) fun k => ?_
    rw [hiter n m t k, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg a) k)
    calc |cov[x n (t - k), ε m t; μ]|
        ≤ (Var[x n (t - k); μ] + Var[ε m t; μ]) / 2 :=
          abs_covariance_le (hx_mem n _) (hε_mem m t)
      _ = (Var[x n t; μ] + σ m ^ 2) / 2 := by rw [hx_stat_var n (t - k) t, hε_var m t]
  have h1a : 0 < 1 - a ^ 2 := by
    have : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
    linarith
  -- The stationary variances.
  have hvar : ∀ n t, Var[x n t; μ] = σ n ^ 2 / (1 - a ^ 2) := by
    intro n t
    have hrec : Var[x n (t + 1); μ] = a ^ 2 * Var[x n t; μ] + σ n ^ 2 := by
      rw [hdyn n t, variance_add ((hx_mem n t).const_mul a) (hε_mem n t), variance_const_mul,
        covariance_const_mul_left, hxε n n t, hε_var n t]
      ring
    rw [hx_stat_var n (t + 1) t] at hrec
    rw [eq_div_iff h1a.ne']
    linear_combination hrec
  -- The stationary covariance.
  have hcov : ∀ t, cov[x 0 t, x 1 t; μ] = c₁₂ / (1 - a ^ 2) := by
    intro t
    have hrec : cov[x 0 (t + 1), x 1 (t + 1); μ] = a ^ 2 * cov[x 0 t, x 1 t; μ] + c₁₂ := by
      have hx0 := (hx_mem 0 t).const_mul a
      have hx1 := (hx_mem 1 t).const_mul a
      rw [hdyn 0 t, hdyn 1 t, covariance_add_left hx0 (hε_mem 0 t) (hx1.add (hε_mem 1 t)),
        covariance_add_right hx0 hx1 (hε_mem 1 t),
        covariance_add_right (hε_mem 0 t) hx1 (hε_mem 1 t)]
      simp only [covariance_const_mul_left, covariance_const_mul_right]
      rw [hxε 0 1 t, covariance_comm (ε 0 t), hxε 1 0 t, hε_cov t]
      ring
    rw [hx_stat_cov (t + 1) t] at hrec
    rw [eq_div_iff h1a.ne']
    linear_combination hrec
  -- The correlations agree.
  have hcorr : ∀ t, correlation (x 0 t) (x 1 t) μ = correlation (ε 0 t) (ε 1 t) μ := by
    intro t
    have hs0 := hσ 0
    have hs1 := hσ 1
    unfold correlation
    rw [hcov t, hvar 0 t, hvar 1 t, hε_cov t, hε_var 0 t, hε_var 1 t,
      show σ 0 ^ 2 / (1 - a ^ 2) * (σ 1 ^ 2 / (1 - a ^ 2)) = (σ 0 * σ 1 / (1 - a ^ 2)) ^ 2 by ring,
      show σ 0 ^ 2 * σ 1 ^ 2 = (σ 0 * σ 1) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    field_simp
  refine ⟨hvar, hcov, hcorr, ?_⟩
  -- The interacting-drivers corollary, by bilinearity.
  intro α β u w _ _ hα hβ _ _ _ _ hεuw
  have hεeq : ∀ n t, ε n t = (fun ω => u * α n t ω) + fun ω => w * β n t ω :=
    fun n t => funext (hεuw n t)
  refine ⟨fun n t => ?_, fun t => ?_⟩
  · rw [hεeq n t, variance_add ((hα n t).const_mul u) ((hβ n t).const_mul w), variance_const_mul,
      variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
    ring
  · rw [hcorr t]
    unfold correlation
    congr 1
    have hα0 := (hα 0 t).const_mul u
    have hβ0 := (hβ 0 t).const_mul w
    have hα1 := (hα 1 t).const_mul u
    have hβ1 := (hβ 1 t).const_mul w
    rw [hεeq 0 t, hεeq 1 t, covariance_add_left hα0 hβ0 (hα1.add hβ1),
      covariance_add_right hα0 hα1 hβ1, covariance_add_right hβ0 hα1 hβ1]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    ring

end WantedExt.Biology.Ecology.MoranEffectWanted

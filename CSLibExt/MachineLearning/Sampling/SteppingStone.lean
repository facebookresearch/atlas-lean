/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sampling.MonteCarlo
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Independence.Integration

/-!
# Stepping-stone estimator of the marginal likelihood

Let `π` be a probability measure on a parameter space `Θ` (a proper prior) and `L : Θ → ℝ` a
nonnegative measurable likelihood with `∫ L dπ < ∞`. For `β ∈ [0, 1]` the power posterior `p_β`
has density `L^β / Z_β` with respect to `π`, where `Z_β = ∫ L^β dπ`; so `Z_0 = 1`, and `Z_1` is the
marginal likelihood. For a schedule `0 = β_0 ≤ β_1 ≤ ⋯ ≤ β_K = 1`, `n ≥ 1` and samples `θ_{k,m}`
(`k < K`, `m < n`) from `p_{β_k}`, the stepping-stone estimate is
`∏_{k<K} (1/n) ∑_{m<n} L(θ_{k,m})^{β_{k+1} - β_k}`. Each ratio `Z_{β_{k+1}} / Z_{β_k}` is the
integral of `L^{β_{k+1} - β_k}` against `p_{β_k}`, and the ratios multiply to `Z_1`. With exact
draws, independent across `k`, the estimate is unbiased: each factor is an importance-sampling
estimate (`integral_isEstimate`). Finally, when `L > 0` π-almost everywhere and
`β ↦ ∫ |ln L| dp_β` is integrable on `[0, 1]`, `ln Z_1 = ∫_0^1 (∫ ln L dp_β) dβ` (path
sampling).

## Main definitions

* `powerNormalizer π L β`: the normalizing constant `Z_β = ∫ L^β dπ`.
* `powerPosterior π L β`: the power posterior `p_β`.
* `steppingStoneEstimate L β K n X`: the stepping-stone estimate.

## Main results

* `integral_powerPosterior_rpow`: `∫ L^γ dp_β = Z_{β+γ} / Z_β` for `β, γ ≥ 0`.
* `powerNormalizer_one_eq_prod`: `Z_1 = ∏_{k<K} Z_{β_{k+1}} / Z_{β_k}`.
* `integral_steppingStoneEstimate`: the stepping-stone estimate is unbiased.
* `log_powerNormalizer_one`: path sampling, `ln Z_1 = ∫_0^1 (∫ ln L dp_β) dβ`.
* `steppingStone_marginalLikelihood`:
  **Stepping-stone estimator of the marginal likelihood**, the three results together.

## Implementation notes

The prior is a probability measure `π`, which covers a proper prior density with respect to a
reference measure. The schedule is a sequence `β : ℕ → ℝ` with `β 0 = 0`, `β K = 1` and
`β k ≤ β (k + 1)` for `k < K`, and the samples are maps `X k m : Ω → Θ` on a probability space
`(Ω, μ)`. Unbiasedness asks only that each `X k m` with `m < n` have law `p_{β_k}` and that the
blocks `(X k m)_{m < n}` be independent across `k`: samples within a block may be dependent, as
the draws of a Markov chain are. In path sampling, `Real.log 0 = 0`, so the finiteness of
`∫ |ln L| dπ`, which forces `L > 0` π-almost everywhere when `ln 0 = -∞`, is the hypothesis
`∀ᵐ θ ∂π, 0 < L θ`.

Xie, Lewis, Fan, Kuo and Chen take a likelihood `f(y | θ, M)`, a proper prior density
`f(θ | M)` and Markov chain Monte Carlo samples `θ_{k-1,i}` from `p_{β_{k-1}}`, with the schedule
`β_k = k / K` ("Steppingstone Sampling") or `β_k = (k / K)^{1/α}` ("A Better Path").

## References

* W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, "Improving marginal likelihood estimation
  for Bayesian phylogenetic model selection", Syst. Biol. 60 (2011) 150–160: Methods,
  "Steppingstone Sampling" and "A Better Path"; Marginal Likelihood Estimation, "Thermodynamic
  Integration".
* M. A. Suchard, P. Lemey, G. Baele, D. L. Ayres, A. J. Drummond and A. Rambaut, "Bayesian
  phylogenetic and phylodynamic data integration using BEAST 1.10", Virus Evol. 4 (2018) vey016:
  Section 3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Sampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

universe u

variable {Θ : Type u} [MeasurableSpace Θ]

/-- **Normalizing constant of a power posterior.** For a measure `π` on a measurable space `Θ`,
a function `L : Θ → ℝ` and `β : ℝ`,

`Z_β = ∫ L(θ)^β dπ(θ)`,

which is `0` when `θ ↦ L(θ)^β` is not integrable.

Source: introduced here, for the normalizing constant `c_β` of the power posterior of W. Xie,
P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, Syst. Biol. 60 (2011) 150–160 (Methods,
"Steppingstone Sampling", first display), which is stated there for a likelihood `f(y | θ, M)`,
a proper prior density `f(θ | M)` and `β` from `0` to `1`. -/
noncomputable def powerNormalizer (π : Measure Θ) (L : Θ → ℝ) (β : ℝ) : ℝ :=
  ∫ θ, L θ ^ β ∂π

/-- **Power posterior.** For a measure `π` on a measurable space `Θ`, a function `L : Θ → ℝ` and
`β : ℝ`, the measure `p_β` with density

`θ ↦ L(θ)^β / Z_β`

with respect to `π`, where `Z_β` is `powerNormalizer π L β`, a quotient by `0` is `0` and a
negative value of the density is read as `0`.

Source: introduced here, for the power posterior `p_β = q_β / c_β` with
`q_β = f(y | θ, M)^β f(θ | M)` of W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, Syst. Biol.
60 (2011) 150–160 (Methods, "Steppingstone Sampling", first display), which is stated there for a
likelihood `f(y | θ, M)`, a proper prior density `f(θ | M)` and `β` from `0` to `1`. -/
noncomputable def powerPosterior (π : Measure Θ) (L : Θ → ℝ) (β : ℝ) : Measure Θ :=
  π.withDensity fun θ ↦ ENNReal.ofReal (L θ ^ β / powerNormalizer π L β)

/-- **Stepping-stone estimate.** For a function `L : Θ → ℝ`, a sequence `β : ℕ → ℝ`, natural
numbers `K` and `n`, and maps `X k m : Ω → Θ`, the stepping-stone estimate at `ω ∈ Ω` is

`∏_{k < K} (1 / n) ∑_{m < n} L(X k m ω)^{β (k + 1) - β k}`,

with `1 / 0` read as `0`.

Source: introduced here, for the steppingstone estimate `r̂_SS = ∏_{k=1}^{K} r̂_{SS,k}` with
`r̂_{SS,k} = (1/n) ∑_{i=1}^{n} f(y | θ_{k-1,i})^{β_k - β_{k-1}}` of W. Xie, P. O. Lewis, Y. Fan,
L. Kuo and M.-H. Chen, Syst. Biol. 60 (2011) 150–160 (Methods, "Steppingstone Sampling"), which is
stated there for a likelihood `f(y | θ, M)`, Markov chain Monte Carlo samples `θ_{k-1,i}` from the
power posterior `p_{β_{k-1}}`, and the schedule `β_k = k / K` (and `β_k = (k / K)^{1/α}` in
"A Better Path"). -/
noncomputable def steppingStoneEstimate {Ω : Type*} (L : Θ → ℝ) (β : ℕ → ℝ) (K n : ℕ)
    (X : ℕ → ℕ → Ω → Θ) (ω : Ω) : ℝ :=
  ∏ k ∈ range K, (n : ℝ)⁻¹ * ∑ m ∈ range n, L (X k m ω) ^ (β (k + 1) - β k)

variable {π : Measure Θ} {L : Θ → ℝ}

/-! ### Power posteriors -/

private theorem rpow_le_one_add {x β : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    x ^ β ≤ 1 + x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [Real.rpow_le_one hx hx1 h0]
  · calc x ^ β ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le h1
      _ = x := Real.rpow_one x
      _ ≤ 1 + x := by linarith

private theorem abs_rpow_mul_log_le {x a b β : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : b < 1)
    (haβ : a ≤ β) (hβb : β ≤ b) : |x ^ β * Real.log x| ≤ 1 / a + x / (1 - b) := by
  have hxb : 0 ≤ x / (1 - b) := div_nonneg hx.le (by linarith)
  rcases le_or_gt x 1 with hx1 | hx1
  · have h := Real.abs_log_mul_self_rpow_lt x β hx hx1 (ha.trans_le haβ)
    rw [mul_comm] at h
    have : 1 / β ≤ 1 / a := one_div_le_one_div_of_le ha haβ
    linarith
  · have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) hlog)]
    have h1 : x ^ β ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx1.le hβb
    have h2 : Real.log x ≤ x ^ (1 - b) / (1 - b) := Real.log_le_rpow_div hx.le (by linarith)
    have h3 : x ^ b * (x ^ (1 - b) / (1 - b)) = x / (1 - b) := by
      rw [mul_div_assoc', ← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
    have : 0 < 1 / a := one_div_pos.mpr ha
    calc x ^ β * Real.log x ≤ x ^ b * (x ^ (1 - b) / (1 - b)) :=
          mul_le_mul h1 h2 hlog (Real.rpow_nonneg hx.le _)
      _ = x / (1 - b) := h3
      _ ≤ 1 / a + x / (1 - b) := by linarith

private theorem integrable_rpow [IsFiniteMeasure π] (hL : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ)
    (hLi : Integrable L π) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    Integrable (fun θ ↦ L θ ^ β) π :=
  ((integrable_const 1).add hLi).mono' (hL.pow_const β).aestronglyMeasurable
    (ae_of_all _ fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hL0 θ) β)]
      exact rpow_le_one_add (hL0 θ) h0 h1)

private theorem powerNormalizer_nonneg (hL0 : ∀ θ, 0 ≤ L θ) (β : ℝ) :
    0 ≤ powerNormalizer π L β :=
  integral_nonneg fun θ ↦ Real.rpow_nonneg (hL0 θ) β

private theorem powerNormalizer_zero [IsProbabilityMeasure π] : powerNormalizer π L 0 = 1 := by
  simp [powerNormalizer]

private theorem powerNormalizer_pos [IsFiniteMeasure π] (hL : Measurable L)
    (hL0 : ∀ θ, 0 ≤ L θ) (hLi : Integrable L π) (h1 : 0 < ∫ θ, L θ ∂π) {β : ℝ} (h0 : 0 ≤ β)
    (hb : β ≤ 1) : 0 < powerNormalizer π L β := by
  have hsupp : 0 < π (Function.support L) :=
    (integral_pos_iff_support_of_nonneg (fun θ ↦ hL0 θ) hLi).1 h1
  refine (integral_pos_iff_support_of_nonneg (fun θ ↦ Real.rpow_nonneg (hL0 θ) β)
    (integrable_rpow hL hL0 hLi h0 hb)).2 (hsupp.trans_le (measure_mono fun θ hθ ↦ ?_))
  exact (Real.rpow_pos_of_pos ((hL0 θ).lt_of_ne (Ne.symm hθ)) β).ne'

private theorem measurable_density (hL : Measurable L) (β : ℝ) :
    Measurable fun θ ↦ ENNReal.ofReal (L θ ^ β / powerNormalizer π L β) :=
  ((hL.pow_const β).div_const _).ennreal_ofReal

/-- **Integrals against a power posterior.** For a measure $\pi$ on a measurable space $\Theta$,
a measurable function $L : \Theta \to \mathbb{R}$ with $L \ge 0$, $\beta \in \mathbb{R}$ and
$g : \Theta \to \mathbb{R}$, let $Z_\beta = \int L^\beta \, d\pi$ and let $p_\beta$ be the power
posterior, the measure with density $L^\beta / Z_\beta$ with respect to $\pi$ (an integral is $0$
when its integrand is not integrable, and a quotient by $0$ is $0$). Then
$\int g \, dp_\beta = \int (L^\beta / Z_\beta) \, g \, d\pi$.

Source: derived here. -/
theorem integral_powerPosterior (hL : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) (β : ℝ) (g : Θ → ℝ) :
    ∫ θ, g θ ∂(powerPosterior π L β) = ∫ θ, L θ ^ β / powerNormalizer π L β * g θ ∂π := by
  rw [powerPosterior, integral_withDensity_eq_integral_toReal_smul (measurable_density hL β)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (hL0 θ) β)
    (powerNormalizer_nonneg hL0 β)), smul_eq_mul]

private theorem integrable_powerPosterior_iff (hL : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) (β : ℝ)
    (g : Θ → ℝ) : Integrable g (powerPosterior π L β) ↔
      Integrable (fun θ ↦ L θ ^ β / powerNormalizer π L β * g θ) π := by
  rw [powerPosterior, integrable_withDensity_iff_integrable_smul' (measurable_density hL β)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (hL0 θ) β)
    (powerNormalizer_nonneg hL0 β)), smul_eq_mul]

/-- **Stepping-stone ratios.** For a measure $\pi$ on a measurable space $\Theta$, a measurable
function $L : \Theta \to \mathbb{R}$ with $L \ge 0$, and $\beta, \gamma \ge 0$, let
$Z_b = \int L^b \, d\pi$ for $b \in \mathbb{R}$ and let $p_\beta$ be the power posterior, the
measure with density $L^\beta / Z_\beta$ with respect to $\pi$ (an integral is $0$ when its
integrand is not integrable, and a quotient by $0$ is $0$). Then the integral of $L^\gamma$
against $p_\beta$ is $Z_{\beta + \gamma} / Z_\beta$.

Source: W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, Syst. Biol. 60 (2011) 150–160
(Methods, "Steppingstone Sampling": $r_{SS,k} = c_{\beta_k} / c_{\beta_{k-1}}$, estimated by
importance sampling with $p_{\beta_{k-1}}$ as importance density, from Equation (1)), for a
likelihood, a proper prior density and $\gamma = \beta_k - \beta_{k-1}$; derived here for any
measure $\pi$ and $\beta, \gamma \ge 0$. -/
theorem integral_powerPosterior_rpow (hL : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∫ θ, L θ ^ γ ∂(powerPosterior π L β) = powerNormalizer π L (β + γ) / powerNormalizer π L β := by
  calc ∫ θ, L θ ^ γ ∂(powerPosterior π L β)
      = ∫ θ, L θ ^ β / powerNormalizer π L β * L θ ^ γ ∂π := integral_powerPosterior hL hL0 β _
    _ = ∫ θ, L θ ^ (β + γ) / powerNormalizer π L β ∂π := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only
        rw [Real.rpow_add_of_nonneg (hL0 θ) hβ hγ]
        ring
    _ = powerNormalizer π L (β + γ) / powerNormalizer π L β := integral_div _ _

/-! ### Schedules and the product of the ratios -/

private theorem schedule_mem {β : ℕ → ℝ} {K : ℕ} (hβ0 : β 0 = 0) (hβK : β K = 1)
    (hβ : ∀ k < K, β k ≤ β (k + 1)) : ∀ k ≤ K, 0 ≤ β k ∧ β k ≤ 1 := by
  have hmono : ∀ i j, i ≤ j → j ≤ K → β i ≤ β j := by
    intro i j hij hjK
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hβ j (by omega))
  intro k hk
  exact ⟨hβ0 ▸ hmono 0 k (Nat.zero_le k) hk, hβK ▸ hmono k K hk le_rfl⟩

/-- **The ratios multiply to the marginal likelihood.** For a probability measure $\pi$ on a
measurable space $\Theta$, a measurable function $L : \Theta \to \mathbb{R}$ with $L \ge 0$, and
reals $\beta_0, \beta_1, \ldots$ with $\beta_0 = 0$, $\beta_K = 1$ and $\beta_k \le \beta_{k+1}$
for $k < K$, let $Z_b = \int L^b \, d\pi$ for $b \in \mathbb{R}$ (an integral is $0$ when its
integrand is not integrable, and a quotient by $0$ is $0$). Then

$$Z_1 = \prod_{k < K} \frac{Z_{\beta_{k+1}}}{Z_{\beta_k}}.$$

Source: W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, Syst. Biol. 60 (2011) 150–160
(Methods, "Steppingstone Sampling", second display, with $c_0 = 1$ for a proper prior), for the
schedule $\beta_k = k / K$; derived here for any such schedule. -/
theorem powerNormalizer_one_eq_prod [IsProbabilityMeasure π] (hL : Measurable L)
    (hL0 : ∀ θ, 0 ≤ L θ) {β : ℕ → ℝ} {K : ℕ} (hβ0 : β 0 = 0) (hβK : β K = 1)
    (hβ : ∀ k < K, β k ≤ β (k + 1)) :
    powerNormalizer π L 1 =
      ∏ k ∈ range K, powerNormalizer π L (β (k + 1)) / powerNormalizer π L (β k) := by
  have hmem := schedule_mem hβ0 hβK hβ
  have hK : K ≠ 0 := by
    rintro rfl
    rw [hβ0] at hβK
    exact zero_ne_one hβK
  by_cases hZ : powerNormalizer π L 1 = 0
  · rw [hZ, eq_comm]
    refine Finset.prod_eq_zero (i := K - 1) (Finset.mem_range.2 (by omega)) ?_
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hK), hβK, hZ, zero_div]
  · have hLi : Integrable L π := by
      by_contra h
      refine hZ ?_
      simp only [powerNormalizer, Real.rpow_one]
      exact integral_undef h
    have h1 : 0 < ∫ θ, L θ ∂π := by
      refine lt_of_le_of_ne (integral_nonneg hL0) (Ne.symm ?_)
      simpa only [powerNormalizer, Real.rpow_one] using hZ
    have hne : ∀ k ≤ K, powerNormalizer π L (β k) ≠ 0 := fun k hk ↦
      (powerNormalizer_pos hL hL0 hLi h1 (hmem k hk).1 (hmem k hk).2).ne'
    have tele : ∀ j ≤ K, ∏ k ∈ range j, powerNormalizer π L (β (k + 1)) /
        powerNormalizer π L (β k) = powerNormalizer π L (β j) / powerNormalizer π L (β 0) := by
      intro j hj
      induction j with
      | zero => simp [div_self (hne 0 (Nat.zero_le _))]
      | succ j ih =>
        rw [Finset.prod_range_succ, ih (by omega)]
        field_simp [hne j (by omega), hne 0 (Nat.zero_le _)]
    rw [tele K le_rfl, hβK, hβ0, powerNormalizer_zero, div_one]

/-! ### Unbiasedness -/

/-- **The stepping-stone estimate is unbiased.** Let $\pi$ be a probability measure on a
measurable space $\Theta$, and $L : \Theta \to \mathbb{R}$ measurable with $L \ge 0$ and
$\int L \, d\pi < \infty$. For $b \in \mathbb{R}$ let $Z_b = \int L^b \, d\pi$ and let $p_b$ be
the power posterior, the measure with density $L^b / Z_b$ with respect to $\pi$ (a quotient by
$0$ is $0$). Let $\beta_0, \beta_1, \ldots$ be reals with $\beta_0 = 0$, $\beta_K = 1$ and
$\beta_k \le \beta_{k+1}$ for $k < K$, and let $n \ne 0$. Let $X_{k,m} : \Omega \to \Theta$ be
measurable maps on a probability space $(\Omega, \mu)$ such that $X_{k,m}$ has law $p_{\beta_k}$
for $k < K$ and $m < n$, and the blocks $(X_{k,m})_{m < n}$, for $k < K$, are independent.
Then the mean of the stepping-stone estimate

$$\prod_{k < K} \frac{1}{n} \sum_{m < n} L(X_{k,m})^{\beta_{k+1} - \beta_k}$$

is $Z_1$.

Source: W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, Syst. Biol. 60 (2011) 150–160
(Methods, "Steppingstone Sampling": "Being a product of independent unbiased estimators,
$\hat r_{SS}$ is itself unbiased"), stated there for Markov chain Monte Carlo samples and the
schedule $\beta_k = k / K$; derived here for the samples and schedules above. -/
theorem integral_steppingStoneEstimate [IsProbabilityMeasure π] (hL : Measurable L)
    (hL0 : ∀ θ, 0 ≤ L θ) (hLi : Integrable L π) {β : ℕ → ℝ} {K : ℕ} (hβ0 : β 0 = 0)
    (hβK : β K = 1) (hβ : ∀ k < K, β k ≤ β (k + 1)) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0) {X : ℕ → ℕ → Ω → Θ}
    (hX : ∀ k m, Measurable (X k m))
    (hlaw : ∀ k < K, ∀ m < n, μ.map (X k m) = powerPosterior π L (β k))
    (hind : iIndepFun (fun (k : Fin K) ω (m : Fin n) ↦ X k m ω) μ) :
    ∫ ω, steppingStoneEstimate L β K n X ω ∂μ = powerNormalizer π L 1 := by
  have hmem := schedule_mem hβ0 hβK hβ
  let F : Fin K → (Fin n → Θ) → ℝ :=
    fun k x ↦ (n : ℝ)⁻¹ * ∑ m : Fin n, L (x m) ^ (β (k + 1) - β k)
  have hrw : ∀ ω, steppingStoneEstimate L β K n X ω = ∏ k : Fin K, F k (fun m ↦ X k m ω) := by
    intro ω
    rw [steppingStoneEstimate, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [F, Fin.sum_univ_eq_sum_range (fun m ↦ L (X k m ω) ^ (β (k + 1) - β k))]
  simp_rw [hrw]
  have hFm : ∀ k, Measurable (F k) := fun k ↦ measurable_const.mul
    (Finset.measurable_sum _ fun m _ ↦ (hL.comp (measurable_pi_apply m)).pow_const _)
  have hXm : ∀ k : Fin K, AEMeasurable (fun ω (m : Fin n) ↦ X k m ω) μ := fun k ↦
    (measurable_pi_iff.2 fun (m : Fin n) ↦ hX k m).aemeasurable
  rw [hind.integral_fun_prod_comp hXm (fun k ↦ (hFm k).aestronglyMeasurable),
    powerNormalizer_one_eq_prod hL hL0 hβ0 hβK hβ, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : (k : ℕ) < K := k.isLt
  have hΔ : 0 ≤ β (k + 1) - β k := sub_nonneg.mpr (hβ k hk)
  let w : Θ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (L θ ^ (β (k + 1) - β k))
  let Y : ℕ → Ω → Θ := fun i ↦ if i < n then X k i else X k 0
  have hw : Measurable w := (hL.pow_const _).ennreal_ofReal
  have hwt : ∀ᵐ θ ∂(powerPosterior π L (β k)), w θ < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hY : ∀ i, Measurable (Y i) := fun i ↦ by
    by_cases hi : i < n
    · simpa only [Y, hi, ↓reduceIte] using hX k i
    · simpa only [Y, hi, ↓reduceIte] using hX k 0
  have hYlaw : ∀ i, μ.map (Y i) = powerPosterior π L (β k) := fun i ↦ by
    by_cases hi : i < n
    · simpa only [Y, hi, ↓reduceIte] using hlaw k hk i hi
    · simpa only [Y, hi, ↓reduceIte] using hlaw k hk 0 (Nat.pos_of_ne_zero hn)
  have hwL : ∀ θ, (w θ).toReal = L θ ^ (β (k + 1) - β k) := fun θ ↦
    ENNReal.toReal_ofReal (Real.rpow_nonneg (hL0 θ) _)
  have hint : Integrable (fun θ ↦ L θ ^ (β (k + 1) - β k)) (powerPosterior π L (β k)) := by
    rw [integrable_powerPosterior_iff hL hL0]
    refine ((integrable_rpow hL hL0 hLi (hmem (k + 1) hk).1 (hmem (k + 1) hk).2).div_const
      (powerNormalizer π L (β k))).congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [div_mul_eq_mul_div, ← Real.rpow_add_of_nonneg (hL0 θ) (hmem k hk.le).1 hΔ,
      add_sub_cancel]
  have hfi : Integrable (fun _ : Θ ↦ (1 : ℝ)) ((powerPosterior π L (β k)).withDensity w) := by
    rw [integrable_withDensity_iff_integrable_smul' hw hwt]
    refine hint.congr (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_one, hwL]
  have key := integral_isEstimate (μ := μ) hw hwt measurable_const hfi hY hYlaw hn
  have hEq : ∀ ω, F k (fun m ↦ X k m ω) = isEstimate w (fun _ ↦ 1) Y n ω := by
    intro ω
    simp only [F, isEstimate, mcEstimate, mul_one,
      Fin.sum_univ_eq_sum_range (fun m ↦ L (X k m ω) ^ (β (k + 1) - β k))]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [Y, hi, ↓reduceIte, hwL]
  simp_rw [hEq]
  rw [key, integral_withDensity_eq_integral_toReal_smul hw hwt]
  simp_rw [smul_eq_mul, mul_one, hwL]
  rw [integral_powerPosterior_rpow hL hL0 (hmem k hk.le).1 hΔ, add_sub_cancel]

/-! ### Path sampling -/

/-- **Path sampling.** Let $\pi$ be a probability measure on a measurable space $\Theta$, and
$L : \Theta \to \mathbb{R}$ measurable with $L \ge 0$, $\int L \, d\pi < \infty$ and $L > 0$
$\pi$-almost everywhere. For $\beta \in \mathbb{R}$ let $Z_\beta = \int L^\beta \, d\pi$ and let
$p_\beta$ be the power posterior, the measure with density $L^\beta / Z_\beta$ with respect to
$\pi$ (an integral is $0$ when its integrand is not integrable, and a quotient by $0$ is $0$). If
$\beta \mapsto \int |\ln L| \, dp_\beta$ is integrable on $[0, 1]$, then
$\ln Z_1 = \int_0^1 (\int \ln L \, dp_\beta) \, d\beta$.

Source: derived here. W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, Syst. Biol. 60 (2011)
150–160, describe thermodynamic integration, which samples the power posteriors along a path
from the prior to the posterior (Marginal Likelihood Estimation, "Thermodynamic Integration";
Methods, "A Better Path"). -/
theorem log_powerNormalizer_one [IsProbabilityMeasure π] (hL : Measurable L)
    (hL0 : ∀ θ, 0 ≤ L θ) (hLi : Integrable L π) (hpos : ∀ᵐ θ ∂π, 0 < L θ)
    (hint : IntervalIntegrable (fun b ↦ ∫ θ, |Real.log (L θ)| ∂(powerPosterior π L b))
      volume 0 1) :
    Real.log (powerNormalizer π L 1) =
      ∫ b in (0 : ℝ)..1, ∫ θ, Real.log (L θ) ∂(powerPosterior π L b) := by
  have h1 : 0 < ∫ θ, L θ ∂π := by
    refine (integral_pos_iff_support_of_nonneg (fun θ ↦ hL0 θ) hLi).2
      (pos_iff_ne_zero.2 fun h ↦ ?_)
    obtain ⟨θ, hθ1, hθ2⟩ := (hpos.and (measure_eq_zero_iff_ae_notMem.1 h)).exists
    exact hθ2 (Function.mem_support.2 hθ1.ne')
  have hZpos : ∀ b ∈ Set.Icc (0 : ℝ) 1, 0 < powerNormalizer π L b := fun b hb ↦
    powerNormalizer_pos hL hL0 hLi h1 hb.1 hb.2
  have hcont : ContinuousOn (powerNormalizer π L) (Set.Icc 0 1) := by
    refine continuousOn_of_dominated (bound := fun θ ↦ 1 + L θ)
      (fun b _ ↦ (hL.pow_const b).aestronglyMeasurable) (fun b hb ↦ ae_of_all _ fun θ ↦ ?_)
      ((integrable_const 1).add hLi) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hL0 θ) b)]
      exact rpow_le_one_add (hL0 θ) hb.1 hb.2
    · filter_upwards [hpos] with θ hθ
      exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl hθ.ne').continuousOn
  have hderivZ : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (powerNormalizer π L) (∫ θ, L θ ^ b * Real.log (L θ) ∂π) b := by
    intro b hb
    have ha : 0 < b / 2 := by linarith [hb.1]
    have hc : (1 + b) / 2 < 1 := by linarith [hb.2]
    have hs : Set.Ioo (b / 2) ((1 + b) / 2) ∈ 𝓝 b :=
      Ioo_mem_nhds (by linarith [hb.1]) (by linarith [hb.2])
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := π) (F := fun c θ ↦ L θ ^ c)
      (F' := fun c θ ↦ L θ ^ c * Real.log (L θ))
      (bound := fun θ ↦ 1 / (b / 2) + L θ / (1 - (1 + b) / 2)) hs
      (Eventually.of_forall fun c ↦ (hL.pow_const c).aestronglyMeasurable)
      (integrable_rpow hL hL0 hLi hb.1.le hb.2.le)
      ((hL.pow_const b).mul hL.log).aestronglyMeasurable
      (by
        filter_upwards [hpos] with θ hθ c hcs
        rw [Real.norm_eq_abs]
        exact abs_rpow_mul_log_le hθ ha hc hcs.1.le hcs.2.le)
      ((integrable_const _).add (hLi.div_const _))
      (by
        filter_upwards [hpos] with θ hθ c _
        exact (Real.hasStrictDerivAt_const_rpow hθ c).hasDerivAt)).2
  have hf' : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun c ↦ Real.log (powerNormalizer π L c))
      (∫ θ, Real.log (L θ) ∂(powerPosterior π L b)) b := by
    intro b hb
    have h := (hderivZ b hb).log (hZpos b (Set.Ioo_subset_Icc_self hb)).ne'
    convert h using 1
    rw [integral_powerPosterior hL hL0, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    ring
  have hint' : IntervalIntegrable (fun b ↦ ∫ θ, Real.log (L θ) ∂(powerPosterior π L b))
      volume 0 1 := by
    refine hint.mono_fun' ?_ (ae_of_all _ fun b ↦ ?_)
    · rw [Set.uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine (measurable_deriv fun c ↦ Real.log (powerNormalizer π L c)).aestronglyMeasurable.congr
        ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun b hb ↦ (hf' b hb).deriv
    · refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [Real.norm_eq_abs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hcont.log fun b hb ↦ (hZpos b hb).ne') hf' hint', powerNormalizer_zero, Real.log_one,
    sub_zero]

/-! ### The stepping-stone estimator -/

/-- **Stepping-stone estimator of the marginal likelihood.** Let $\pi$ be a probability measure on
a measurable space $\Theta$ (a proper prior), $L : \Theta \to \mathbb{R}$ measurable with
$L \ge 0$ and $\int L \, d\pi < \infty$ (a likelihood), and $\beta_0, \beta_1, \ldots$ reals with
$\beta_0 = 0$, $\beta_K = 1$ and $\beta_k \le \beta_{k+1}$ for $k < K$. For $b \in \mathbb{R}$ let
$Z_b = \int L^b \, d\pi$ (`powerNormalizer π L b`) and let $p_b$ be the power posterior, the
measure with density $L^b / Z_b$ with respect to $\pi$ (`powerPosterior π L b`); an integral is
$0$ when its integrand is not integrable, and a quotient by $0$ is $0$. Then:

1. $Z_0 = 1$; for every $k < K$,
   $Z_{\beta_{k+1}} / Z_{\beta_k} = \int L^{\beta_{k+1} - \beta_k} \, dp_{\beta_k}$; and
   $Z_1 = \prod_{k < K} Z_{\beta_{k+1}} / Z_{\beta_k}$;
2. for every probability space $(\Omega, \mu)$, every $n \ne 0$ and all measurable maps
   $X_{k,m} : \Omega \to \Theta$ such that $X_{k,m}$ has law $p_{\beta_k}$ for $k < K$ and
   $m < n$, and the blocks $(X_{k,m})_{m < n}$, for $k < K$, are independent, the
   stepping-stone estimate
   $\prod_{k < K} \frac{1}{n} \sum_{m < n} L(X_{k,m})^{\beta_{k+1} - \beta_k}$
   (`steppingStoneEstimate L β K n X`) has mean $Z_1$;
3. if $L > 0$ $\pi$-almost everywhere and $b \mapsto \int |\ln L| \, dp_b$ is integrable on
   $[0, 1]$, then $\ln Z_1 = \int_0^1 (\int \ln L \, dp_b) \, db$.

In item 2, $\Omega$ lies in the universe of $\Theta$.

Source: W. Xie, P. O. Lewis, Y. Fan, L. Kuo and M.-H. Chen, "Improving marginal likelihood
estimation for Bayesian phylogenetic model selection", Syst. Biol. 60 (2011) 150–160, Methods,
"Steppingstone Sampling": $c_0 = 1$ for a proper prior, the product of the $K$ ratios (second
display) and their estimates by importance sampling with $p_{\beta_{k-1}}$ as importance density,
for item 1, and "Being a product of independent unbiased estimators, $\hat r_{SS}$ is itself
unbiased", for item 2, stated there for a likelihood, a proper prior density, Markov chain Monte
Carlo samples and the schedule $\beta_k = k / K$. Derived here: items 1 and 2 for any probability
measure $\pi$ and any such schedule, and item 3, for the thermodynamic integration that the same
article describes (Marginal Likelihood Estimation, "Thermodynamic Integration"). M. A. Suchard,
P. Lemey, G. Baele, D. L. Ayres, A. J. Drummond and A. Rambaut, Virus Evol. 4 (2018) vey016,
Section 3, list path sampling, stepping-stone and generalized stepping-stone sampling among the
marginal likelihood estimators of BEAST 1.10. -/
theorem steppingStone_marginalLikelihood [IsProbabilityMeasure π] (hL : Measurable L)
    (hL0 : ∀ θ, 0 ≤ L θ) (hLi : Integrable L π) {β : ℕ → ℝ} {K : ℕ} (hβ0 : β 0 = 0)
    (hβK : β K = 1) (hβ : ∀ k < K, β k ≤ β (k + 1)) :
    (powerNormalizer π L 0 = 1 ∧
      (∀ k < K, powerNormalizer π L (β (k + 1)) / powerNormalizer π L (β k) =
        ∫ θ, L θ ^ (β (k + 1) - β k) ∂(powerPosterior π L (β k))) ∧
      powerNormalizer π L 1 =
        ∏ k ∈ range K, powerNormalizer π L (β (k + 1)) / powerNormalizer π L (β k)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ)
      (X : ℕ → ℕ → Ω → Θ), n ≠ 0 → (∀ k m, Measurable (X k m)) →
      (∀ k < K, ∀ m < n, μ.map (X k m) = powerPosterior π L (β k)) →
      iIndepFun (fun (k : Fin K) ω (m : Fin n) ↦ X k m ω) μ →
      ∫ ω, steppingStoneEstimate L β K n X ω ∂μ = powerNormalizer π L 1) ∧
    ((∀ᵐ θ ∂π, 0 < L θ) →
      IntervalIntegrable (fun b ↦ ∫ θ, |Real.log (L θ)| ∂(powerPosterior π L b)) volume 0 1 →
      Real.log (powerNormalizer π L 1) =
        ∫ b in (0 : ℝ)..1, ∫ θ, Real.log (L θ) ∂(powerPosterior π L b)) := by
  have hmem := schedule_mem hβ0 hβK hβ
  refine ⟨⟨powerNormalizer_zero, fun k hk ↦ ?_, powerNormalizer_one_eq_prod hL hL0 hβ0 hβK hβ⟩,
    fun μ _ n X hn hX hlaw hind ↦
      integral_steppingStoneEstimate hL hL0 hLi hβ0 hβK hβ hn hX hlaw hind,
    fun hpos hint ↦ log_powerNormalizer_one hL hL0 hLi hpos hint⟩
  rw [integral_powerPosterior_rpow hL hL0 (hmem k hk.le).1 (sub_nonneg.mpr (hβ k hk)),
    add_sub_cancel]

end Cslib.MachineLearning.Sampling

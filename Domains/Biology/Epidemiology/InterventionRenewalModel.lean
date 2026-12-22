/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multiplicative intervention effects with a weekly random walk

The semi-mechanistic renewal model of Sharma et al. (2021) for estimating the effects of
non-pharmaceutical interventions (NPIs) on transmission: the instantaneous reproduction number of a
location is its reproduction number at the start of the period, multiplied by one factor for each
active intervention and by the exponential of a latent weekly random walk, and drives a discrete
renewal equation for the expected infections, from which noisy infections and the expected cases
and deaths are computed.

## Main definitions

* `IsInterventionRenewalModel`: the model's equations.

## Main results

* `reproduction_eq_mul_exp_neg_sum`: activating a set `S` of interventions multiplies the
  reproduction number by `exp (-∑ i ∈ S, β i)`.
* `log_reproduction`: the log reproduction number is linear in the intervention indicators.
* `walk_eq_of_not_weekBoundary`, `walk_eq_sum`, `variance_walk`: the random walk changes only on
  days `t ≥ 14` divisible by `7`, is the sum of the weekly increments so far, and has variance
  `σ_R²` times their number.
* `reproduction_eq_of_exponential_growth`: under exponential growth of the expected infections at
  rate `r`, the reproduction number is `1 / ∑_{τ=1}^{32} e^{-rτ} π_GI(τ)`, the Euler–Lotka
  reproduction number (`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber`) of the
  generation-interval weights at growth rate `r`.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., "Understanding the effectiveness of
government interventions against the resurgence of COVID-19 in Europe", Nature Communications 12
(2021), 5820, https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number",
"Infection process", "Observation model for cases" and "Observation model for deaths".
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.InterventionRenewalModel

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

variable {Ω L I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- **Multiplicative intervention effects with a weekly random walk** (the renewal model of
Sharma et al. 2021). Days are integers `t`, the period starting at day `0`; `L` is the type of
locations and `I` the finite type of interventions, all random quantities being functions on the
sample space `Ω` with probability measure `μ`. The model holds when:

* the reproduction numbers at the start of the period in the absence of interventions are positive,
  `R̃₀(l) > 0`, and each intervention indicator `x_{i,t,l}` is `0` or `1` (`1` when intervention
  `i` is active in location `l` on day `t`); the effects `β_i` are real, shared across locations;
* the generation-interval weights `π_GI(τ)`, the case-delay weights `p_C(τ)` and the death weights
  `p_D(l, τ)` are nonnegative (no normalization is imposed; the source takes `p_D(l, τ)` to be the
  location's infection fatality rate times the infection-to-death delay distribution);
* `R_{t,l} = R̃₀(l) ∏_i exp(-β_i x_{i,t,l}) · exp(z_{t,l})` for all days and locations;
* the weekly random walk satisfies `z_{t,l} = 0` for `t ≤ 13` and, for `t ≥ 14`,
  `z_{t,l} = z_{t-1,l} + ε_{⌊(t-14)/7⌋, l}` if `t ≡ 0 (mod 7)` and `z_{t,l} = z_{t-1,l}`
  otherwise, where the increments `ε_{j,l}` (`j = 0, 1, …`) are independent, each with law
  `𝒩(0, σ_R²)`;
* the expected infections follow the discrete renewal equation
  `N̄_{t,l} = R_{t,l} ∑_{τ=1}^{32} N̄_{t-τ,l} π_GI(τ)` on every day `t ≥ 0` of the period (the
  values before day `0` are the seed, left free);
* the realized infections are `N_{t,l} = softplus(N̄_{t,l} + ϵ_{t,l}) = log(1 + exp(N̄_{t,l} +
  ϵ_{t,l}))`, each `ϵ_{t,l}` with law `𝒩(0, 5²)` (only this law is specified, as in the source);
* the expected cases and deaths are the discrete convolutions
  `ȳ^C_{t,l} = ∑_{τ=0}^{31} N_{t-τ,l} p_C(τ)` and `ȳ^D_{t,l} = ∑_{τ=0}^{63} N_{t-τ,l} p_D(l, τ)`.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number", "Infection process",
"Observation model for cases" and "Observation model for deaths". -/
def IsInterventionRenewalModel (μ : Measure Ω) (R₀ : L → ℝ) (β : I → ℝ) (x : I → ℤ → L → ℝ)
    (σR : ℝ≥0) (πGI pC : ℕ → ℝ) (pD : L → ℕ → ℝ) (ε : ℕ → L → Ω → ℝ) (εN : ℤ → L → Ω → ℝ)
    (R z Nbar N yC yD : ℤ → L → Ω → ℝ) : Prop :=
  (∀ l, 0 < R₀ l) ∧ (∀ i t l, x i t l = 0 ∨ x i t l = 1) ∧
  (∀ τ, 0 ≤ πGI τ) ∧ (∀ τ, 0 ≤ pC τ) ∧ (∀ l τ, 0 ≤ pD l τ) ∧
  (∀ t l ω, R t l ω = R₀ l * (∏ i, exp (-(β i * x i t l))) * exp (z t l ω)) ∧
  (∀ t l ω, t ≤ 13 → z t l ω = 0) ∧
  (∀ t l ω, 14 ≤ t → z t l ω =
    if t % 7 = 0 then z (t - 1) l ω + ε ((t - 14) / 7).toNat l ω else z (t - 1) l ω) ∧
  iIndepFun (fun p : ℕ × L => ε p.1 p.2) μ ∧
  (∀ j l, HasLaw (ε j l) (gaussianReal 0 (σR ^ 2)) μ) ∧
  (∀ t l ω, 0 ≤ t →
    Nbar t l ω = R t l ω * ∑ τ ∈ Icc (1 : ℕ) 32, Nbar (t - τ) l ω * πGI τ) ∧
  (∀ t l ω, N t l ω = log (1 + exp (Nbar t l ω + εN t l ω))) ∧
  (∀ t l, HasLaw (εN t l) (gaussianReal 0 25) μ) ∧
  (∀ t l ω, yC t l ω = ∑ τ ∈ range 32, N (t - τ) l ω * pC τ) ∧
  (∀ t l ω, yD t l ω = ∑ τ ∈ range 64, N (t - τ) l ω * pD l τ)

/-- **Activating interventions multiplies the reproduction number** (Sharma et al. 2021, derived
here from the model's product form). Let `R = R̃₀ ∏_i exp(-β_i x_i) · exp(z)` and
`R' = R̃₀ ∏_i exp(-β_i x'_i) · exp(z)` be the reproduction numbers of the same location and day
under intervention indicators `x` and `x'` that agree outside a finite set `S` of interventions,
with every intervention of `S` inactive under `x` (`x_i = 0`) and active under `x'`
(`x'_i = 1`). Then `R' = R · exp(-∑_{i ∈ S} β_i)`; so when `R ≠ 0` the relative reduction
`1 - R'/R` is `1 - exp(-∑_{i ∈ S} β_i)`, whatever the location, the day and the other
interventions. For a single intervention `i`, take `S = {i}`.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number". -/
theorem reproduction_eq_mul_exp_neg_sum {R R' R₀ zt : ℝ} {β x x' : I → ℝ} {S : Finset I}
    (hR : R = R₀ * (∏ i, exp (-(β i * x i))) * exp zt)
    (hR' : R' = R₀ * (∏ i, exp (-(β i * x' i))) * exp zt)
    (hoff : ∀ i ∉ S, x' i = x i) (h0 : ∀ i ∈ S, x i = 0) (h1 : ∀ i ∈ S, x' i = 1) :
    R' = R * exp (-∑ i ∈ S, β i) ∧ (R ≠ 0 → 1 - R' / R = 1 - exp (-∑ i ∈ S, β i)) := by
  classical
  have hsum : ∑ i, β i * x' i = ∑ i, β i * x i + ∑ i ∈ S, β i := by
    have h : ∀ i, β i * x' i = β i * x i + if i ∈ S then β i else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi, h0 i hi, h1 i hi]
      · simp [hi, hoff i hi]
    rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hprod : ∀ y : I → ℝ, ∏ i, exp (-(β i * y i)) = exp (-∑ i, β i * y i) := by
    intro y
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hmain : R' = R * exp (-∑ i ∈ S, β i) := by
    rw [hR', hR, hprod, hprod, hsum, neg_add, Real.exp_add]
    ring
  refine ⟨hmain, fun hR0 => ?_⟩
  rw [hmain, mul_div_cancel_left₀ _ hR0]

/-- **The log reproduction number is linear in the indicators** (Sharma et al. 2021, derived here).
In the renewal model of intervention effects, `log R_{t,l} = log R̃₀(l) - ∑_i β_i x_{i,t,l} +
z_{t,l}` for every day, location and outcome.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number". -/
theorem log_reproduction {μ : Measure Ω} {R₀ : L → ℝ} {β : I → ℝ} {x : I → ℤ → L → ℝ}
    {σR : ℝ≥0} {πGI pC : ℕ → ℝ} {pD : L → ℕ → ℝ} {ε : ℕ → L → Ω → ℝ} {εN : ℤ → L → Ω → ℝ}
    {R z Nbar N yC yD : ℤ → L → Ω → ℝ}
    (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    (t : ℤ) (l : L) (ω : Ω) :
    log (R t l ω) = log (R₀ l) - ∑ i, β i * x i t l + z t l ω := by
  obtain ⟨hR₀, -, -, -, -, hR, -⟩ := hM
  have hprod : ∏ i, exp (-(β i * x i t l)) = exp (-∑ i, β i * x i t l) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  rw [hR, hprod, Real.log_mul (mul_pos (hR₀ l) (Real.exp_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul (hR₀ l).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-- **The random walk changes only at week boundaries** (Sharma et al. 2021). In the renewal model
of intervention effects, `z_{t,l} = z_{t-1,l}` on every day `t` that is not a day `t ≥ 14`
divisible by `7`; so `z` is constant on the first fourteen days and on each later week.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number". -/
theorem walk_eq_of_not_weekBoundary {μ : Measure Ω} {R₀ : L → ℝ} {β : I → ℝ}
    {x : I → ℤ → L → ℝ} {σR : ℝ≥0} {πGI pC : ℕ → ℝ} {pD : L → ℕ → ℝ} {ε : ℕ → L → Ω → ℝ}
    {εN : ℤ → L → Ω → ℝ} {R z Nbar N yC yD : ℤ → L → Ω → ℝ}
    (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    {t : ℤ} (ht : ¬ (14 ≤ t ∧ t % 7 = 0)) (l : L) (ω : Ω) :
    z t l ω = z (t - 1) l ω := by
  obtain ⟨-, -, -, -, -, -, hz0, hz, -⟩ := hM
  by_cases h14 : 14 ≤ t
  · rw [hz t l ω h14, ite_eq_right_iff.mpr (fun h => absurd ⟨h14, h⟩ ht)]
  · rw [hz0 t l ω (by omega), hz0 (t - 1) l ω (by omega)]

/-- **The random walk is the sum of the weekly increments so far** (Sharma et al. 2021, derived
here). In the renewal model of intervention effects, on every day `t`,
`z_{t,l} = ∑_{k < n(t)} ε_{k,l}`, where `n(t) = max(⌊t/7⌋ - 1, 0)` is the number of days
`7j ≤ t` with `j ≥ 2`, the days on which the walk has moved.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number". -/
theorem walk_eq_sum {μ : Measure Ω} {R₀ : L → ℝ} {β : I → ℝ} {x : I → ℤ → L → ℝ}
    {σR : ℝ≥0} {πGI pC : ℕ → ℝ} {pD : L → ℕ → ℝ} {ε : ℕ → L → Ω → ℝ} {εN : ℤ → L → Ω → ℝ}
    {R z Nbar N yC yD : ℤ → L → Ω → ℝ}
    (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    (t : ℤ) (l : L) (ω : Ω) :
    z t l ω = ∑ k ∈ range (t / 7 - 1).toNat, ε k l ω := by
  obtain ⟨-, -, -, -, -, -, hz0, hz, -⟩ := hM
  by_cases h13 : t ≤ 13
  · rw [hz0 t l ω h13, show (t / 7 - 1).toNat = 0 by omega, Finset.range_zero, Finset.sum_empty]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = 13 + k := ⟨(t - 13).toNat, by omega⟩
    clear h13
    induction k with
    | zero =>
      rw [hz0 _ l ω (by omega), show ((13 : ℤ) + ((0 : ℕ) : ℤ)) / 7 - 1 = 0 by norm_num]
      simp
    | succ k ih =>
      rw [show ((13 : ℤ) + ((k + 1 : ℕ) : ℤ)) = 13 + (k : ℤ) + 1 by push_cast; ring,
        hz _ l ω (by omega), show (13 : ℤ) + k + 1 - 1 = 13 + k by ring, ih]
      by_cases h7 : ((13 : ℤ) + k + 1) % 7 = 0
      · simp only [h7, ↓reduceIte]
        rw [show ((13 + (k : ℤ) + 1) / 7 - 1).toNat =
            ((13 + (k : ℤ)) / 7 - 1).toNat + 1 by omega, Finset.sum_range_succ,
          show ((13 + (k : ℤ) + 1 - 14) / 7).toNat = ((13 + (k : ℤ)) / 7 - 1).toNat by omega]
      · simp only [h7, ↓reduceIte]
        rw [show ((13 + (k : ℤ) + 1) / 7 - 1).toNat =
            ((13 + (k : ℤ)) / 7 - 1).toNat by omega]

/-- **Variance of the random walk** (Sharma et al. 2021, derived here). In the renewal model of
intervention effects, for a fixed scale `σ_R`, the walk `z_{t,l}` has variance `σ_R²` times the
number of days `7j ≤ t` with `j ≥ 2`, that is, of the integers `j` with `2 ≤ j ≤ ⌊t/7⌋`. (The
Gaussian laws of the increments make `μ` a probability measure.)

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Reproduction number". -/
theorem variance_walk {μ : Measure Ω} {R₀ : L → ℝ} {β : I → ℝ}
    {x : I → ℤ → L → ℝ} {σR : ℝ≥0} {πGI pC : ℕ → ℝ} {pD : L → ℕ → ℝ} {ε : ℕ → L → Ω → ℝ}
    {εN : ℤ → L → Ω → ℝ} {R z Nbar N yC yD : ℤ → L → Ω → ℝ}
    (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    (t : ℤ) (l : L) :
    variance (z t l) μ = (σR : ℝ) ^ 2 * (Finset.Icc 2 (t / 7)).card := by
  have hsum : z t l = ∑ k ∈ range (t / 7 - 1).toNat, ε k l := by
    funext ω
    rw [walk_eq_sum hM t l ω, Finset.sum_apply]
  obtain ⟨-, -, -, -, -, -, -, -, hind, hlaw, -⟩ := hM
  have hmem : ∀ k, MemLp (ε k l) 2 μ := fun k =>
    (hlaw k l).memLp (memLp_id_gaussianReal' 2 (by simp))
  have hvar : ∀ k, variance (ε k l) μ = (σR : ℝ) ^ 2 := by
    intro k
    rw [(hlaw k l).variance_eq, variance_id_gaussianReal]
    simp
  rw [hsum, IndepFun.variance_sum (fun k _ => hmem k)]
  · rw [Finset.sum_congr rfl (fun k _ => hvar k), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Int.card_Icc, show t / 7 + 1 - 2 = t / 7 - 1 by ring]
    ring
  · intro k _ k' _ hkk'
    exact hind.indepFun (i := (k, l)) (j := (k', l)) (by simp [hkk'])

/-- The moment generating function at `-r` of the measure with mass `π_GI(τ) ≥ 0` at each
`τ = 1, …, 32` is `∑_{τ=1}^{32} e^{-rτ} π_GI(τ)`. -/
private lemma mgf_generationWeights {πGI : ℕ → ℝ} (hπ : ∀ τ, 0 ≤ πGI τ) (r : ℝ) :
    mgf id (∑ τ ∈ Icc (1 : ℕ) 32, ENNReal.ofReal (πGI τ) • Measure.dirac (τ : ℝ)) (-r) =
      ∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ := by
  rw [mgf, integral_finsetSum_measure (fun τ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hπ τ), smul_eq_mul, id,
    neg_mul, mul_comm]

/-- **Reproduction number under exponential growth** (Sharma et al. 2021, derived here from the
renewal equation). In the renewal model of intervention effects, if in some location and outcome
the expected infections grow at a constant exponential rate, `N̄_{t,l} = C e^{rt}` for all days `t`
with `C ≠ 0`, then on every day `t ≥ 0` of the period the reproduction number is
`R_{t,l} = 1 / ∑_{τ=1}^{32} e^{-rτ} π_GI(τ)` (and that sum is nonzero). This is the Euler–Lotka
reproduction number `1 / M_g(-r)` (`MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber`)
of the generation-interval weights at growth rate `r`, where `g` is the measure with mass
`π_GI(τ)` at each `τ = 1, …, 32`.

Source: M. Sharma, S. Mindermann, C. Rogers-Smith et al., Nature Communications 12 (2021), 5820,
https://doi.org/10.1038/s41467-021-26013-4, Methods: "Infection process"; J. Wallinga and
M. Lipsitch, "How generation intervals shape the relationship between growth rates and
reproductive numbers", Proceedings of the Royal Society B 274 (2007), 599–604,
https://doi.org/10.1098/rspb.2006.3754, equation (2.9). -/
theorem reproduction_eq_of_exponential_growth {μ : Measure Ω} {R₀ : L → ℝ} {β : I → ℝ}
    {x : I → ℤ → L → ℝ} {σR : ℝ≥0} {πGI pC : ℕ → ℝ} {pD : L → ℕ → ℝ} {ε : ℕ → L → Ω → ℝ}
    {εN : ℤ → L → Ω → ℝ} {R z Nbar N yC yD : ℤ → L → Ω → ℝ}
    (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    {l : L} {ω : Ω} {C r : ℝ} (hC : C ≠ 0) (hexp : ∀ t : ℤ, Nbar t l ω = C * exp (r * t))
    {t : ℤ} (ht : 0 ≤ t) :
    (∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ) ≠ 0 ∧
      R t l ω = 1 / ∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ ∧
      R t l ω = MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
        (∑ τ ∈ Icc (1 : ℕ) 32, ENNReal.ofReal (πGI τ) • Measure.dirac (τ : ℝ)) r := by
  have hπ : ∀ τ, 0 ≤ πGI τ := hM.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hren, -⟩ := hM
  have h := hren t l ω ht
  simp only [hexp] at h
  have hsum : ∑ τ ∈ Icc (1 : ℕ) 32, C * exp (r * ↑(t - (τ : ℤ))) * πGI τ =
      C * exp (r * t) * ∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [show r * ((t - (τ : ℤ) : ℤ) : ℝ) = r * t + -(r * τ) by push_cast; ring, Real.exp_add]
    ring
  rw [hsum] at h
  have hpos : C * exp (r * t) ≠ 0 := mul_ne_zero hC (Real.exp_pos _).ne'
  have hone : R t l ω * ∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ = 1 := by
    have h' : C * exp (r * t) * (R t l ω * ∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ) =
        C * exp (r * t) * 1 := by
      linear_combination -h
    exact mul_left_cancel₀ hpos h'
  have hS : (∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hone
    exact zero_ne_one hone
  have hR : R t l ω = 1 / ∑ τ ∈ Icc (1 : ℕ) 32, exp (-(r * τ)) * πGI τ := by
    rw [eq_div_iff hS, hone]
  refine ⟨hS, hR, ?_⟩
  rw [MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber,
    mgf_generationWeights hπ r, hR, one_div]

end Domains.Biology.Epidemiology.InterventionRenewalModel

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import MathlibExt.Probability.Distributions.ExponentialMemoryless
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Statistics.WaldInequalities

/-!
# Oviposition rate from the gonotrophic cycle

An adult female mosquito dies at the constant per-capita rate `μ`, so that her lifespan `L` has
the exponential law `expMeasure μ`, of mean `1 / μ`. While alive she lays `ε` eggs at the end of
each gonotrophic cycle of length `δ`, at the ages `δ, 2 * δ, 3 * δ, …` she reaches:
`eggsLaid ε δ L`, `ε` times the number of `j ≥ 1` with `j * δ ≤ L`. The daily oviposition rate
`ovipositionRate ε δ ν` is the expected number of eggs laid in a lifetime divided by the
expected lifetime, for a lifespan of law `ν`.

## Main result

* `oviposition_rate_of_gonotrophic_cycle`: for `μ > 0`, `δ > 0` and all real `ε`, `εmax`, with
  `p = exp (-(μ * δ))` and `β = ovipositionRate ε δ (expMeasure μ)`,
  - the age `j * δ` is reached with probability `p ^ j` for every natural `j`; the expected
    number of eggs laid in a lifetime is the sum of the series `∑_{j ≥ 1} ε * p ^ j`, which is
    `ε * p / (1 - p) = ε / (exp (μ * δ) - 1)`; and the expected lifetime is `1 / μ`;
  - `β = ε * μ / (exp (μ * δ) - 1) = ε / δ * (μ * δ / (exp (μ * δ) - 1))`; the rate
    `βmax = ovipositionRate εmax δ (expMeasure μ)` at the batch size `εmax` is
    `εmax * μ / (exp (μ * δ) - 1)`; `ε ≤ εmax` gives `β ≤ βmax`, and `ε < εmax` gives
    `β < βmax`;
  - with `ε` and `δ` fixed, `β → ε / δ` as `μ → 0⁺`; on `μ > 0`, `β` is non-increasing in `μ`
    for `ε ≥ 0` and strictly decreasing for `ε > 0`.

## Proof

The number of `j ≥ 1` with `j * δ ≤ L` is `⌊L / δ⌋₊`, and `n < ⌊L / δ⌋₊` exactly when
`(n + 1) * δ ≤ L`. The tail-sum formula `MeasureTheory.lintegral_enat_eq_tsum` and the survival
function of the exponential law give the expected number of completed cycles as the geometric
series `∑_{n ≥ 0} p ^ (n + 1) = p / (1 - p)`; the mean of the exponential law is
`ProbabilityTheory.integral_id_expMeasure`. For the limit and the monotonicity,
`β = ε / δ * g (μ * δ)` with `g x = x / (exp x - 1)`, the reciprocal of the slope of `exp`
between `0` and `x`: it tends to `1 / exp' 0 = 1` as `x → 0`, and it is strictly decreasing on
`(0, ∞)` because `exp` is strictly convex.

## References

* M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez, A. C. Ghani,
  "Modelling the impact of vector control interventions on *Anopheles gambiae* population
  dynamics", Parasites & Vectors 4 (2011), 153, https://doi.org/10.1186/1756-3305-4-153,
  Methods: under "Mosquito growth rate and reproduction number", the proportions
  `exp (-(δ * μ))`, `exp (-(2 * δ * μ))`, … surviving one, two, … gonotrophic cycles and the
  expected lifetime egg output
  `ε * (exp (-(δ * μ)) + exp (-(2 * δ * μ)) + ⋯) = ε / (exp (δ * μ) - 1)`;
  under "Oviposition", Eqs. (2)–(3), the oviposition rate as the expected lifetime egg output
  divided by the expected lifetime `1 / μ`, its value `βmax` at the maximum batch size `εmax`,
  and the bounds `ε ≤ εmax` and `β ≤ βmax`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace Domains.Biology.Epidemiology.OvipositionRate

/-- **Eggs laid in a lifetime in the gonotrophic-cycle oviposition model.** The number of eggs
laid by a female that dies at age `L` and lays `ε` eggs at each age `j * δ`, `j ≥ 1`, that she
reaches: `ε` times the number of natural numbers `j ≥ 1` with `j * δ ≤ L`, counted by
`Set.ncard`, which gives `0` for an infinite set. -/
noncomputable def eggsLaid (ε δ L : ℝ) : ℝ :=
  ε * {j : ℕ | 1 ≤ j ∧ (j : ℝ) * δ ≤ L}.ncard

/-- **Daily oviposition rate in the gonotrophic-cycle oviposition model.** For a law `ν` of the
lifespan of an adult female, a probability measure on `ℝ`, the expected number of eggs laid in a
lifetime, `∫ L, eggsLaid ε δ L ∂ν`, divided by the expected lifetime `∫ L, L ∂ν`. The same
formula defines it for every measure `ν` on `ℝ`; a Bochner integral of a non-integrable function
is `0`, and `x / 0 = 0`. -/
noncomputable def ovipositionRate (ε δ : ℝ) (ν : Measure ℝ) : ℝ :=
  (∫ L, eggsLaid ε δ L ∂ν) / ∫ L, L ∂ν

-- For `δ > 0`, the ages `j * δ ≤ L` with `j ≥ 1` are those with `j ≤ ⌊L / δ⌋₊`.
theorem ncard_mul_le_eq_floor {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    {j : ℕ | 1 ≤ j ∧ (j : ℝ) * δ ≤ L}.ncard = ⌊L / δ⌋₊ := by
  have h : {j : ℕ | 1 ≤ j ∧ (j : ℝ) * δ ≤ L} = ↑(Finset.Icc 1 ⌊L / δ⌋₊) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
    refine and_congr_right fun hj => ?_
    rw [Nat.le_floor_iff' (by omega), le_div_iff₀ hδ]
  rw [h, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

-- For `δ > 0`, a female of lifespan `L` lays `ε * ⌊L / δ⌋₊` eggs.
theorem eggsLaid_eq_mul_floor (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    eggsLaid ε δ L = ε * ⌊L / δ⌋₊ := by
  rw [eggsLaid, ncard_mul_le_eq_floor hδ]

-- Under the exponential law of rate `μ > 0`, the age `t ≥ 0` is reached with probability
-- `exp (-(μ * t))`.
private theorem expMeasure_real_le {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    (expMeasure μ).real {L | t ≤ L} = Real.exp (-(μ * t)) := by
  have := isProbabilityMeasure_expMeasure hμ
  have hsing : expMeasure μ {t} = 0 :=
    withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  rw [show {L : ℝ | t ≤ L} = Ici t from rfl, ← measureReal_congr (Ioi_ae_eq_Ici' hsing),
    survival_eq_one_sub_cdf, cdf_expMeasure_eq hμ, ite_eq_left ht, sub_sub_cancel]

-- The age `j * δ` is reached with probability `exp (-(μ * δ)) ^ j`.
private theorem expMeasure_real_mul_le {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (j : ℕ) :
    (expMeasure μ).real {L | (j : ℝ) * δ ≤ L} = Real.exp (-(μ * δ)) ^ j := by
  rw [expMeasure_real_le hμ (by positivity), ← Real.exp_nat_mul]
  congr 1
  ring

-- The expected number of completed cycles, as a lower integral, is `∑_{n ≥ 0} p ^ (n + 1)`.
private theorem lintegral_floor {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    ∫⁻ L, (⌊L / δ⌋₊ : ℝ≥0∞) ∂expMeasure μ =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(μ * δ)) ^ (n + 1)) := by
  have := isProbabilityMeasure_expMeasure hμ
  have hset : ∀ n : ℕ, {L : ℝ | ((n : ℕ) : WithTop ℕ) < ((⌊L / δ⌋₊ : ℕ) : WithTop ℕ)} =
      {L | ((n + 1 : ℕ) : ℝ) * δ ≤ L} := by
    intro n
    ext L
    simp only [Set.mem_ofPred_eq, Nat.cast_lt]
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff' (by omega), le_div_iff₀ hδ]
  have h := lintegral_enat_eq_tsum (expMeasure μ)
    (T := fun L => ((⌊L / δ⌋₊ : ℕ) : WithTop ℕ)) fun n => by
      rw [hset n]
      exact measurableSet_Ici
  calc ∫⁻ L, (⌊L / δ⌋₊ : ℝ≥0∞) ∂expMeasure μ
      = ∫⁻ L, (((⌊L / δ⌋₊ : ℕ) : ℕ∞) : ℝ≥0∞) ∂expMeasure μ := by simp
    _ = ∑' n : ℕ, expMeasure μ {L | ((n : ℕ) : WithTop ℕ) < ((⌊L / δ⌋₊ : ℕ) : WithTop ℕ)} := h
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(μ * δ)) ^ (n + 1)) := by
      congr 1
      funext n
      rw [hset n, ← expMeasure_real_mul_le hμ hδ (n + 1), ofReal_measureReal]

-- The expected number of completed cycles is `p / (1 - p)`.
private theorem integral_floor {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    ∫ L, (⌊L / δ⌋₊ : ℝ) ∂expMeasure μ =
      Real.exp (-(μ * δ)) / (1 - Real.exp (-(μ * δ))) := by
  have hp0 : 0 ≤ Real.exp (-(μ * δ)) := (Real.exp_pos _).le
  have hp1 : Real.exp (-(μ * δ)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hμ hδ))
  have hsum : HasSum (fun n : ℕ => Real.exp (-(μ * δ)) ^ (n + 1))
      (Real.exp (-(μ * δ)) / (1 - Real.exp (-(μ * δ)))) := by
    have h := (hasSum_geometric_of_lt_one hp0 hp1).mul_left (Real.exp (-(μ * δ)))
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using h
  have hmeas : Measurable fun L : ℝ => (⌊L / δ⌋₊ : ℝ) :=
    measurable_from_nat.comp (measurable_id.div_const δ).nat_floor
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun L => Nat.cast_nonneg _)
    hmeas.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [lintegral_floor hμ hδ, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    hsum.summable, hsum.tsum_eq, ENNReal.toReal_ofReal (by positivity)]

-- `exp (-x) / (1 - exp (-x)) = 1 / (exp x - 1)` for `x > 0`.
private theorem exp_neg_div_one_sub {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) = 1 / (Real.exp x - 1) := by
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.2 hx
  have h2 : Real.exp x - 1 ≠ 0 := by linarith
  rw [Real.exp_neg, div_eq_div_iff (by
    rw [sub_ne_zero, ne_comm, inv_ne_one]; exact h1.ne') h2]
  field_simp

-- The oviposition rate under the exponential law of rate `μ > 0` is `ε * μ / (exp (μ * δ) - 1)`.
theorem ovipositionRate_expMeasure (ε : ℝ) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    ovipositionRate ε δ (expMeasure μ) = ε * μ / (Real.exp (μ * δ) - 1) := by
  rw [ovipositionRate, integral_id_expMeasure hμ]
  simp_rw [eggsLaid_eq_mul_floor ε hδ]
  rw [integral_const_mul, integral_floor hμ hδ, exp_neg_div_one_sub (mul_pos hμ hδ)]
  field_simp

-- The slope `(exp x - 1) / x` of `exp` between `0` and `x > 0` is positive.
private theorem exp_sub_one_div_pos {x : ℝ} (hx : 0 < x) : 0 < (Real.exp x - 1) / x :=
  div_pos (by linarith [Real.add_one_lt_exp hx.ne']) hx

-- `x / (exp x - 1)` tends to `1` as `x → 0`, `x ≠ 0`.
private theorem tendsto_div_exp_sub_one :
    Tendsto (fun x : ℝ => x / (Real.exp x - 1)) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_exp 0)).inv₀
    (by rw [Real.exp_zero]; exact one_ne_zero)
  rw [Real.exp_zero, inv_one] at h
  refine h.congr fun x => ?_
  rw [slope_def_field, Real.exp_zero, sub_zero, inv_div]

-- `x / (exp x - 1)` is strictly antitone on `(0, ∞)`.
private theorem strictAntiOn_div_exp_sub_one :
    StrictAntiOn (fun x : ℝ => x / (Real.exp x - 1)) (Ioi 0) := by
  intro x hx y hy hxy
  have hs := strictConvexOn_exp.secant_strict_mono (mem_univ 0) (mem_univ x) (mem_univ y)
    (ne_of_gt hx) (ne_of_gt hy) hxy
  simp only [Real.exp_zero, sub_zero] at hs
  have hx' := exp_sub_one_div_pos (Set.mem_Ioi.1 hx)
  dsimp only
  rw [← one_div_div (Real.exp x - 1) x, ← one_div_div (Real.exp y - 1) y] at *
  exact one_div_lt_one_div_of_lt hx' hs

-- For `μ > 0`, `β = ε / δ * g (μ * δ)` with `g x = x / (exp x - 1)`.
private theorem ovipositionRate_eq_div_mul {ε μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    ovipositionRate ε δ (expMeasure μ) = ε / δ * (μ * δ / (Real.exp (μ * δ) - 1)) := by
  rw [ovipositionRate_expMeasure ε hμ hδ]
  field_simp

/-- **Oviposition rate from the gonotrophic cycle.** Let the lifespan $L$ of an adult female
mosquito have the exponential law of rate $\mu > 0$ (`expMeasure μ`: she dies at the constant
per-capita rate $\mu$), and let her lay $\varepsilon$ eggs at the end of each gonotrophic cycle
of length $\delta > 0$, at the ages $\delta, 2 \cdot \delta, 3 \cdot \delta, \dots$ she reaches,
so that she lays `eggsLaid ε δ L` eggs in her lifetime: $\varepsilon$ times the number of
$j \ge 1$ with $j \cdot \delta \le L$. Let $\beta$ be `ovipositionRate ε δ (expMeasure μ)`, the
expected number of eggs laid in a lifetime divided by the expected lifetime, and write
$p = e^{-\mu \cdot \delta}$. Then, for all real $\varepsilon$ and $\varepsilon_{\max}$:

1. For every natural number $j$, the proportion of females surviving $j$ gonotrophic cycles,
   $P(L \ge j \cdot \delta)$, is $p^j$. The expected number of eggs laid in a lifetime is the
   sum of the series $\sum_{j \ge 1} \varepsilon \cdot p^j$, which is
   $\varepsilon \cdot p / (1 - p) = \varepsilon / (e^{\mu \cdot \delta} - 1)$, and the expected
   lifetime is $1 / \mu$.
2. $\beta = \varepsilon \cdot \mu / (e^{\mu \cdot \delta} - 1)$, which is
   $(\varepsilon / \delta) \cdot x / (e^x - 1)$ with $x = \mu \cdot \delta$. The rate at the
   batch size $\varepsilon_{\max}$, $\beta_{\max}$ = `ovipositionRate εmax δ (expMeasure μ)`, is
   $\varepsilon_{\max} \cdot \mu / (e^{\mu \cdot \delta} - 1)$. If
   $\varepsilon \le \varepsilon_{\max}$, then $\beta \le \beta_{\max}$; if
   $\varepsilon < \varepsilon_{\max}$, as when some eggs of a batch of $\varepsilon_{\max}$ are
   laid in unsuitable sites or fail to hatch, then $\beta < \beta_{\max}$.
3. With $\varepsilon$ and $\delta$ fixed, $\beta \to \varepsilon / \delta$ as $\mu \to 0^+$, that
   is, as $\mu \cdot \delta \to 0^+$. For $\mu$ in $(0, \infty)$, $\beta$ is non-increasing in
   $\mu$ if $\varepsilon \ge 0$, and strictly decreasing in $\mu$ if $\varepsilon > 0$.

M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez and A. C. Ghani,
"Modelling the impact of vector control interventions on *Anopheles gambiae* population
dynamics", Parasites & Vectors 4 (2011), 153, Methods, give the survival proportions and the
series of clause 1 with its sum ("Mosquito growth rate and reproduction number"), and the
oviposition rate as the expected lifetime egg output divided by the expected lifetime, its value
$\beta_{\max}$ at the maximum batch size and the bound $\beta \le \beta_{\max}$ ("Oviposition",
Eqs. (2)–(3)). -/
theorem oviposition_rate_of_gonotrophic_cycle {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (ε εmax : ℝ) :
    (∀ j : ℕ, (expMeasure μ).real {L | (j : ℝ) * δ ≤ L} = Real.exp (-(μ * δ)) ^ j) ∧
    HasSum (fun j : ℕ => ε * Real.exp (-(μ * δ)) ^ (j + 1))
      (∫ L, eggsLaid ε δ L ∂expMeasure μ) ∧
    ∫ L, eggsLaid ε δ L ∂expMeasure μ =
      ε * Real.exp (-(μ * δ)) / (1 - Real.exp (-(μ * δ))) ∧
    ε * Real.exp (-(μ * δ)) / (1 - Real.exp (-(μ * δ))) = ε / (Real.exp (μ * δ) - 1) ∧
    ∫ L, L ∂expMeasure μ = 1 / μ ∧
    ovipositionRate ε δ (expMeasure μ) = ε * μ / (Real.exp (μ * δ) - 1) ∧
    ε * μ / (Real.exp (μ * δ) - 1) = ε / δ * (μ * δ / (Real.exp (μ * δ) - 1)) ∧
    ovipositionRate εmax δ (expMeasure μ) = εmax * μ / (Real.exp (μ * δ) - 1) ∧
    (ε ≤ εmax → ovipositionRate ε δ (expMeasure μ) ≤ ovipositionRate εmax δ (expMeasure μ)) ∧
    (ε < εmax → ovipositionRate ε δ (expMeasure μ) < ovipositionRate εmax δ (expMeasure μ)) ∧
    Tendsto (fun m => ovipositionRate ε δ (expMeasure m)) (𝓝[>] 0) (𝓝 (ε / δ)) ∧
    (0 ≤ ε → AntitoneOn (fun m => ovipositionRate ε δ (expMeasure m)) (Ioi 0)) ∧
    (0 < ε → StrictAntiOn (fun m => ovipositionRate ε δ (expMeasure m)) (Ioi 0)) := by
  have hx : 0 < μ * δ := mul_pos hμ hδ
  have hD : 0 < Real.exp (μ * δ) - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  -- The expected number of eggs laid in a lifetime.
  have hmean : ∫ L, eggsLaid ε δ L ∂expMeasure μ =
      ε * (Real.exp (-(μ * δ)) / (1 - Real.exp (-(μ * δ)))) := by
    simp_rw [eggsLaid_eq_mul_floor ε hδ]
    rw [integral_const_mul, integral_floor hμ hδ]
  have hp0 : 0 ≤ Real.exp (-(μ * δ)) := (Real.exp_pos _).le
  have hp1 : Real.exp (-(μ * δ)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have hsum : HasSum (fun j : ℕ => ε * Real.exp (-(μ * δ)) ^ (j + 1))
      (∫ L, eggsLaid ε δ L ∂expMeasure μ) := by
    rw [hmean]
    have h := ((hasSum_geometric_of_lt_one hp0 hp1).mul_left (Real.exp (-(μ * δ)))).mul_left ε
    simpa [pow_succ, mul_comm, mul_left_comm, div_eq_mul_inv] using h
  -- `β` as a function of `ε` is multiplication by `μ / (exp (μ * δ) - 1) > 0`.
  have hrate : ∀ e : ℝ, ovipositionRate e δ (expMeasure μ) = e * (μ / (Real.exp (μ * δ) - 1)) :=
    fun e => by rw [ovipositionRate_expMeasure e hμ hδ, mul_div_assoc]
  have hc : 0 < μ / (Real.exp (μ * δ) - 1) := div_pos hμ hD
  -- `β (m) = ε / δ * g (m * δ)` for `m > 0`, with `g` strictly antitone on `(0, ∞)`.
  have hanti : ∀ ⦃a⦄, a ∈ Ioi (0 : ℝ) → ∀ ⦃b⦄, b ∈ Ioi (0 : ℝ) → a < b →
      b * δ / (Real.exp (b * δ) - 1) < a * δ / (Real.exp (a * δ) - 1) := by
    intro a ha b hb hab
    exact strictAntiOn_div_exp_sub_one (mul_pos (Set.mem_Ioi.1 ha) hδ)
      (mul_pos (Set.mem_Ioi.1 hb) hδ) (mul_lt_mul_of_pos_right hab hδ)
  refine ⟨expMeasure_real_mul_le hμ hδ, hsum, by rw [hmean, mul_div_assoc], ?_,
    by rw [integral_id_expMeasure hμ, one_div], ovipositionRate_expMeasure ε hμ hδ, ?_,
    ovipositionRate_expMeasure εmax hμ hδ,
    fun h => by rw [hrate, hrate]; exact mul_le_mul_of_nonneg_right h hc.le,
    fun h => by rw [hrate, hrate]; exact mul_lt_mul_of_pos_right h hc, ?_, ?_, ?_⟩
  · rw [mul_div_assoc, exp_neg_div_one_sub hx, mul_one_div]
  · field_simp
  · -- The limit: `m * δ → 0` within `x ≠ 0` as `m → 0⁺`, and `g → 1` there.
    have hlim : Tendsto (fun m : ℝ => m * δ) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun m : ℝ => m * δ) (𝓝 0) (𝓝 (0 * δ)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with m hm
        exact (mul_pos hm hδ).ne'
    have h := (tendsto_div_exp_sub_one.comp hlim).const_mul (ε / δ)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact (ovipositionRate_eq_div_mul hm hδ).symm
  · intro hε a ha b hb hab
    dsimp only
    rw [ovipositionRate_eq_div_mul ha hδ, ovipositionRate_eq_div_mul hb hδ]
    rcases hab.lt_or_eq with hab | rfl
    · exact mul_le_mul_of_nonneg_left (hanti ha hb hab).le (div_nonneg hε hδ.le)
    · exact le_rfl
  · intro hε a ha b hb hab
    dsimp only
    rw [ovipositionRate_eq_div_mul ha hδ, ovipositionRate_eq_div_mul hb hδ]
    exact mul_lt_mul_of_pos_left (hanti ha hb hab) (div_pos hε hδ)

end Domains.Biology.Epidemiology.OvipositionRate

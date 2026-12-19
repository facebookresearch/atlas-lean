/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Pareto
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic

/-!
# Unbounded price competition with an arbitrary positive equilibrium revenue

There is one unit of demand, the lower of two quotes wins, and one seller has priority at a tie.
Prices have no upper bound. Revenues, unlike the quotes themselves, have finite expectation
at the exhibited equilibria. Nonnegative integrals keep that distinction explicit.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal
open ProbabilityTheory (paretoMeasure)

namespace MathlibExt.GameTheory.EqualRevenuePricing

/-- **Unbounded distribution of quotes.** For scale $c>0$, draw $u$ uniformly from $(0,1]$
and quote $c/u$. The minimum possible quote is $c$ and the upper tail is unbounded. The
pushforward is a Borel measure on the real line; the construction takes no mass from $u=0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.b, pp. 91–92, asks for a mixed pricing equilibrium
for each target revenue. The reciprocal-uniform construction is supplied here. -/
def quotes (c : ℝ) : Measure ℝ :=
  Measure.map (fun u : ℝ => c / u) (volume.restrict (Ioc 0 1))

private theorem prob (c : ℝ) : IsProbabilityMeasure (quotes c) := by
  constructor; simp [quotes, Measure.map_apply (by fun_prop : Measurable (fun u : ℝ => c / u)),
    Real.volume_Ioc]

private theorem support {c : ℝ} (hc : 0 < c) : ∀ᵐ x ∂quotes c, c ≤ x := by
  rw [quotes, ae_map_iff (by fun_prop) measurableSet_Ici]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
    with u hu
  apply (le_div_iff₀ hu.1).2; nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hu.2)]

private theorem atomless {c : ℝ} (hc : 0 < c) : NullSingletonClass (quotes c) := by
  constructor; intro a; rw [quotes, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy; change c / x = a at hx; change c / y = a at hy
  have h := hx.trans hy.symm; simpa [div_eq_mul_inv, hc.ne'] using h

private theorem tail (c : ℝ) (p : ℝ) (hp : 0 < p) :
    quotes c (Ici p) = ENNReal.ofReal (min 1 (c / p)) := by
  rw [quotes, Measure.map_apply (by fun_prop) measurableSet_Ici,
    Measure.restrict_apply ((by fun_prop : Measurable (fun u : ℝ => c / u)) measurableSet_Ici)]
  have eq : (fun u : ℝ => c / u) ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 (min 1 (c / p)) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨h, hu, h1⟩; exact ⟨hu, h1, (le_div_iff₀ hp).2 (by linarith [(le_div_iff₀ hu).1 h])⟩
    · rintro ⟨hu, h1, h⟩; exact ⟨(le_div_iff₀ hu).2 (by linarith [(le_div_iff₀ hp).1 h]), hu, h1⟩
  rw [eq, Real.volume_Ioc, sub_zero]

/-- **The reciprocal-uniform quotes follow the Pareto law.** For every scale $c>0$, the law of
$c/u$ with $u$ uniform on $(0,1]$ is the Pareto distribution with scale $c$ and shape one, which
has density $c/x^2$ on $[c,\infty)$ and zero elsewhere. For $c=0$ the reciprocal-uniform law is
the point mass at zero, so the hypothesis $c>0$ is needed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.b, pp. 91–92, asks for a mixed pricing equilibrium
for each target revenue. The identification with the Pareto law is proved here. -/
theorem quotes_eq_paretoMeasure {c : ℝ} (hc : 0 < c) :
    quotes c = paretoMeasure c 1 := by
  have := prob c
  have := ProbabilityTheory.isProbabilityMeasure_paretoMeasure hc one_pos
  have low : paretoMeasure c 1 (Iio c) = 0 := by
    rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
    exact ProbabilityTheory.lintegral_paretoPDF_of_le le_rfl
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rcases le_or_gt a c with ha | ha
  · have one (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio c) = 0) : μ (Ici a) = 1 := by
      refine (prob_compl_eq_zero_iff measurableSet_Ici).1 (measure_mono_null ?_ hμ)
      intro x hx; simp only [compl_Ici, mem_Iio] at hx ⊢; linarith
    rw [one _ low, one]
    have h := support hc
    rw [ae_iff] at h
    simp only [not_le] at h; exact h
  · have hpos : 0 < a := hc.trans ha
    rw [tail c a hpos, min_eq_right ((div_le_one hpos).2 ha.le), paretoMeasure,
      withDensity_apply _ measurableSet_Ici,
      setLIntegral_congr_fun measurableSet_Ici
        (fun x hx => ProbabilityTheory.paretoPDF_of_le (ha.le.trans hx))]
    have hint : IntegrableOn (fun x : ℝ => 1 * c ^ (1 : ℝ) * x ^ (-(1 + 1) : ℝ)) (Ici a) :=
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hpos)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint, integral_Ici_eq_integral_Ioi,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hpos]
    · congr 1; norm_num [Real.rpow_neg_one, div_eq_mul_inv]
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have : 0 < x := hpos.trans_le hx
      positivity

/-- **Revenue from two competing quotes.** For strictly positive prices the seller receives its
own quote $p$ if it is below the rival's $q$, or at equality when it has tie priority. Otherwise
it receives zero. Negative or zero own prices give zero in this nonnegative extension.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.b, pp. 91–92, specifies all demand going to the
cheaper club and priority for club one. The nonnegative integral formulation is used here. -/
def revenue (fav : Bool) (p q : ℝ) : ℝ≥0∞ :=
  if p < q ∨ (fav = true ∧ p = q) then ENNReal.ofReal p else 0

private theorem measurable_pay (fav : Bool) :
    Measurable (fun z : ℝ × ℝ => revenue fav z.1 z.2) := by
  unfold revenue; apply Measurable.ite _ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_fst measurable_snd).union
    ((MeasurableSet.const _).inter (measurableSet_eq_fun measurable_fst measurable_snd))

private theorem fixed_price_quotes {c : ℝ} (hc : 0 < c) (fav : Bool) (p : ℝ) (hp : 0 < p) :
    ∫⁻ q, revenue fav p q ∂quotes c = ENNReal.ofReal (min p c) := by
  let := atomless hc
  let S := if fav then Ici p else Ioi p
  have ms : MeasurableSet S := by cases fav <;> simp [S]
  have ev (q : ℝ) : q ∈ S ↔ p < q ∨ fav = true ∧ p = q := by
    cases fav <;> simp [S, le_iff_lt_or_eq]
  have pt (q : ℝ) : revenue fav p q = S.indicator (fun _ => ENNReal.ofReal p) q := by
    by_cases h : q ∈ S <;> simp [revenue, Set.indicator, h, ← ev]
  have ms' : quotes c S = quotes c (Ici p) := by
    cases fav
    · exact measure_congr Ioi_ae_eq_Ici
    · rfl
  simp_rw [pt]; rw [lintegral_indicator ms, lintegral_const, Measure.restrict_apply_univ, ms',
    tail c p hp, ← ENNReal.ofReal_mul hp.le]
  congr 1; rw [mul_min_of_nonneg _ _ hp.le, mul_one]; field_simp

/-- **Pure-deviation revenue against a Pareto quote.** Against a rival quoting from the Pareto
law with scale $c>0$ and shape one (`ProbabilityTheory.paretoMeasure c 1`), any price $p>0$
earns exactly $\min(p,c)$ in expectation, with either tie priority. In particular all prices
at least $c$ are best replies and all smaller positive prices are strictly worse.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.b, pp. 91–92, asks for a mixed equilibrium of
specified revenue. The exact deviation formula and its tie qualification are proved here. -/
theorem fixed_price {c : ℝ} (hc : 0 < c) (fav : Bool) (p : ℝ) (hp : 0 < p) :
    ∫⁻ q, revenue fav p q ∂paretoMeasure c 1 = ENNReal.ofReal (min p c) := by
  rw [← quotes_eq_paretoMeasure hc]; exact fixed_price_quotes hc fav p hp

private theorem price_equilibrium_quotes {c : ℝ} (hc : 0 < c) (fav : Bool) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, 0 < p) :
    IsProbabilityMeasure (quotes c) ∧ (∀ᵐ p ∂quotes c, 0 < p) ∧
      (∫⁻ z, revenue fav z.1 z.2 ∂(quotes c).prod (quotes c)) = ENNReal.ofReal c ∧
      (∫⁻ z, revenue fav z.1 z.2 ∂μ.prod (quotes c)) ≤ ENNReal.ofReal c ∧
      ((∫⁻ z, revenue fav z.1 z.2 ∂μ.prod (quotes c)) = ENNReal.ofReal c ↔ ∀ᵐ p ∂μ, c ≤ p) := by
  let := prob c
  have eval (ν : Measure ℝ) [IsProbabilityMeasure ν] (hn : ∀ᵐ p ∂ν, 0 < p) :
      (∫⁻ z, revenue fav z.1 z.2 ∂ν.prod (quotes c)) = ∫⁻ p, ENNReal.ofReal (min p c) ∂ν := by
    rw [lintegral_prod _ (measurable_pay fav).aemeasurable]; apply lintegral_congr_ae
    filter_upwards [hn] with p hp using fixed_price_quotes hc fav p hp
  have hs := support hc
  have hpos : ∀ᵐ p ∂quotes c, 0 < p := hs.mono (fun _ h => hc.trans_le h)
  rw [eval _ hpos, eval _ hμ]
  have cap : (fun p : ℝ => ENNReal.ofReal (min p c)) ≤ᵐ[μ] fun _ => ENNReal.ofReal c :=
    Eventually.of_forall fun p => ENNReal.ofReal_le_ofReal (min_le_right ..)
  have ub := lintegral_mono_ae cap; simp only [lintegral_const, measure_univ, mul_one] at ub
  refine ⟨prob c, hpos, ?_, ub, ?_⟩
  · calc _ = ∫⁻ _ : ℝ, ENNReal.ofReal c ∂quotes c := lintegral_congr_ae
              (hs.mono (fun _ h => by rw [min_eq_right h]))
         _ = _ := by simp
  · constructor
    · intro eq
      have heq := ae_eq_of_ae_le_of_lintegral_le cap (lt_of_le_of_lt ub ENNReal.ofReal_lt_top).ne
        (aemeasurable_const) (by simpa using eq.ge)
      filter_upwards [heq, hμ] with p e hp
      change ENNReal.ofReal (min p c) = ENNReal.ofReal c at e
      have h := congrArg ENNReal.toReal e
      rw [ENNReal.toReal_ofReal (le_min hp.le hc.le), ENNReal.toReal_ofReal hc.le] at h
      exact min_eq_right_iff.mp h
    · intro h; calc _ = ∫⁻ _ : ℝ, ENNReal.ofReal c ∂μ := lintegral_congr_ae
                          (h.mono (fun _ hx => by rw [min_eq_right hx]))
                    _ = _ := by simp

/-- **Prescribed revenues and all independent mixed best replies.** For every $c>0$ the
Pareto law with scale $c$ and shape one (`ProbabilityTheory.paretoMeasure c 1`) is a
probability on positive prices. With independent draws, both sellers
earn $c$, including the seller without priority at ties. Every independent Borel deviation on
positive prices earns at most $c$; equality holds exactly when it places probability one on
prices at least $c$. These are revenues per customer, not expected posted prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.b, pp. 91–92, asks for existence of a mixed Nash
equilibrium of any positive specified revenue. The product-measure construction and complete
best-reply characterization for each constructed equilibrium are proved here. -/
theorem price_equilibrium {c : ℝ} (hc : 0 < c) (fav : Bool) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, 0 < p) :
    IsProbabilityMeasure (paretoMeasure c 1) ∧ (∀ᵐ p ∂paretoMeasure c 1, 0 < p) ∧
      (∫⁻ z, revenue fav z.1 z.2 ∂(paretoMeasure c 1).prod (paretoMeasure c 1)) =
        ENNReal.ofReal c ∧
      (∫⁻ z, revenue fav z.1 z.2 ∂μ.prod (paretoMeasure c 1)) ≤ ENNReal.ofReal c ∧
      ((∫⁻ z, revenue fav z.1 z.2 ∂μ.prod (paretoMeasure c 1)) = ENNReal.ofReal c ↔
        ∀ᵐ p ∂μ, c ≤ p) := by
  rw [← quotes_eq_paretoMeasure hc]; exact price_equilibrium_quotes hc fav μ hμ

/-- **Finite revenue despite an infinite mean posted price.** For every positive target $c$,
the expected posted price under the Pareto law with scale $c$ and shape one
(`ProbabilityTheory.paretoMeasure c 1`) is infinite. In contrast, when both sellers use
independent draws from that law, each has finite expected revenue
$c$, whether or not it has priority at a tie. The prices have no imposed cap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.b, pp. 91–92, asks for prescribed positive seller
revenue. The distinction between the mean quote and the equilibrium revenue is proved here. -/
theorem infinite_quote_finite_revenue {c : ℝ} (hc : 0 < c) (fav : Bool) :
    (∫⁻ p, ENNReal.ofReal p ∂paretoMeasure c 1) = ⊤ ∧
      (∫⁻ z, revenue fav z.1 z.2 ∂(paretoMeasure c 1).prod (paretoMeasure c 1)) =
        ENNReal.ofReal c := by
  rw [← quotes_eq_paretoMeasure hc]
  let := prob c
  refine ⟨?_,
    (price_equilibrium_quotes hc fav _ ((support hc).mono fun _ h => hc.trans_le h)).2.2.1⟩
  rw [quotes, lintegral_map (by fun_prop) (by fun_prop)]
  by_contra finite
  have pos : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun u => c / u) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with u hu using div_nonneg hc.le hu.1.le
  have integr := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) pos).mp finite
  simp only [div_eq_mul_inv] at integr
  have inv := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne') (fun u : ℝ => u⁻¹)).1 integr
  have bad := intervalIntegrable_inv_iff.mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 inv)
  norm_num [uIcc_of_le zero_le_one] at bad

end MathlibExt.GameTheory.EqualRevenuePricing

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Interval

/-!
# The frontier of knowledge converges to a Fréchet distribution

Buera and Oberfield's model of the diffusion of ideas: the frontier of knowledge `F_t(q)`, the
fraction of goods whose best productivity is at most `q`, evolves as new ideas arrive, each
combining an original component `z`, arriving at the rate `A_t(z) = α_t z^{-θ}` above `z`, with an
insight `q'` drawn from a source distribution `G_t`, into the productivity `z q'^β`.
`hasDerivAt_log_frontier_and_tendsto` shows that the growth rate of `ln F_t(q)` is
`-α_t q^{-θ}` times the `βθ` moment of `G_t`, and that, rescaled by the stock of knowledge
`λ_t^{1/θ}`, the frontier converges to the Fréchet distribution `e^{-q^{-θ}}` when `λ_t → ∞`.

## Implementation notes

The frontier and the source distribution at each time are probability measures `F t` and `G t` on
`ℝ`, whose distribution functions are `q ↦ (F t (Iic q)).toReal` and `q ↦ (G t (Iic q)).toReal`.
The integrals over `(0, ∞)` in `dG_t` are Bochner integrals, which agree with the source's whenever
its integrals of nonnegative functions are finite, as the evolution equation requires. At each time
the source distribution has finite $\beta\theta$ moment on $(0,\infty)$. This expresses the
finiteness of the arrival rate in (2) at $q=1$, since $\alpha_t>0$; it does not follow from the tail
limit. The stock of knowledge `knowledgeStock` is a lower Lebesgue integral in `[0, ∞]`.

Under the power law, `∫_0^∞ A_t(q/q'^β) dG_t(q') = α_t q^{-θ} ∫_0^∞ x^{βθ} dG_t(x)`, which is the
first claim. Integrating it from `0` to `t ≥ 0`, by the fundamental theorem of calculus (the
derivative of `-ln F_t(1)` being nonnegative, hence integrable), gives
`F_t(p) = F_0(p) e^{-(λ_t - λ_0) p^{-θ}}`; at `p = λ_t^{1/θ} q` this is
`F_0(λ_t^{1/θ} q) e^{-(1 - λ_0/λ_t) q^{-θ}}`, which tends to `e^{-q^{-θ}}`.

## References

* F. J. Buera and E. Oberfield, "The global diffusion of ideas", Econometrica 88 (2020), 83–114.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Domains.Economics.FrechetFrontier

-- The stock of knowledge `λ_t = ∫_{-∞}^t α_τ ∫_0^∞ x^{βθ} dG_τ(x) dτ`, in `[0, ∞]`. The inner
-- integral is a Bochner integral over `(0, ∞)`: it is the source's when the `βθ` moment of `G_τ`
-- on `(0, ∞)` is finite, and zero otherwise.
noncomputable def knowledgeStock (α : ℝ → ℝ) (G : ℝ → Measure ℝ) (β θ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Iic t, ENNReal.ofReal (α τ * ∫ x in Ioi 0, x ^ (β * θ) ∂(G τ))

-- Under the power law, `∫_0^∞ a (q/q'^β)^{-θ} dG(q') = a q^{-θ} ∫_0^∞ x^{βθ} dG(x)` for `q > 0`.
theorem integral_arrival_eq (G : Measure ℝ) (a β θ : ℝ) {q : ℝ} (hq : 0 < q) :
    ∫ q' in Ioi 0, a * (q / q' ^ β) ^ (-θ) ∂G =
      a * q ^ (-θ) * ∫ x in Ioi 0, x ^ (β * θ) ∂G := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [Real.div_rpow hq.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, mul_neg,
    Real.rpow_neg hx.le, div_inv_eq_mul]
  ring

-- The first claim, from the evolution equation alone.
theorem hasDerivAt_log_frontier_of_evolution {θ β : ℝ} {F G : ℝ → Measure ℝ} {α : ℝ → ℝ}
    (hevol : ∀ t q, 0 < q → HasDerivAt (fun s => Real.log (F s (Iic q)).toReal)
      (-∫ q' in Ioi 0, α t * (q / q' ^ β) ^ (-θ) ∂(G t)) t) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun s => Real.log (F s (Iic q)).toReal)
      (-(α t * q ^ (-θ) * ∫ x in Ioi 0, x ^ (β * θ) ∂(G t))) t := by
  rw [← integral_arrival_eq (G t) (α t) β θ hq]
  exact hevol t q hq

-- Integrating the evolution equation from `0` to `t ≥ 0`:
-- `F_t(p) = F_0(p) e^{-(λ_t - λ_0) p^{-θ}}`.
theorem frontier_eq {θ β : ℝ} {F G : ℝ → Measure ℝ} {α : ℝ → ℝ}
    (hpos : ∀ t q, 0 < q → 0 < (F t (Iic q)).toReal) (hα : ∀ t, 0 < α t)
    (hevol : ∀ t q, 0 < q → HasDerivAt (fun s => Real.log (F s (Iic q)).toReal)
      (-∫ q' in Ioi 0, α t * (q / q' ^ β) ^ (-θ) ∂(G t)) t)
    (hfin : knowledgeStock α G β θ 0 ≠ ∞) {t : ℝ} (ht : 0 ≤ t) {p : ℝ} (hp : 0 < p) :
    (F t (Iic p)).toReal = (F 0 (Iic p)).toReal * Real.exp (-(((knowledgeStock α G β θ t).toReal -
      (knowledgeStock α G β θ 0).toReal) * p ^ (-θ))) := by
  set m : ℝ → ℝ := fun τ => ∫ x in Ioi 0, x ^ (β * θ) ∂(G τ) with hm
  have hm0 : ∀ τ, 0 ≤ m τ := fun τ =>
    setIntegral_nonneg measurableSet_Ioi fun x hx => Real.rpow_nonneg (le_of_lt hx) _
  have hnn : ∀ τ, 0 ≤ α τ * m τ := fun τ => mul_nonneg (hα τ).le (hm0 τ)
  -- `α_τ m_τ` is integrable on `(0, t]`: it is the nonnegative derivative of `-ln F_τ(1)`.
  have hd1 : ∀ s, HasDerivAt (fun s => -Real.log (F s (Iic 1)).toReal) (α s * m s) s := by
    intro s
    have h := (hasDerivAt_log_frontier_of_evolution hevol s one_pos).neg
    rw [Real.one_rpow, mul_one, neg_neg] at h
    exact h
  have hint : IntegrableOn (fun s => α s * m s) (Ioc 0 t) :=
    intervalIntegral.integrableOn_deriv_of_nonneg
      (fun s _ => (hd1 s).continuousAt.continuousWithinAt) (fun s _ => hd1 s) (fun s _ => hnn s)
  -- The fundamental theorem of calculus at `p`.
  have hd : ∀ s, HasDerivAt (fun s => Real.log (F s (Iic p)).toReal)
      (-p ^ (-θ) * (α s * m s)) s := by
    intro s
    have h := hasDerivAt_log_frontier_of_evolution hevol s hp
    convert h using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 hint).const_mul (-p ^ (-θ)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht] at hftc
  -- The stock of knowledge at `t` is the stock at `0` plus the integral over `(0, t]`.
  have hstock : knowledgeStock α G β θ t =
      knowledgeStock α G β θ 0 + ENNReal.ofReal (∫ s in Ioc 0 t, α s * m s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), knowledgeStock,
      knowledgeStock, ← Iic_union_Ioc_eq_Iic ht,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
  have hdiff : (knowledgeStock α G β θ t).toReal - (knowledgeStock α G β θ 0).toReal =
      ∫ s in Ioc 0 t, α s * m s := by
    rw [hstock, ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s _ => hnn s)]
    ring
  rw [hdiff]
  have hlog : Real.log (F t (Iic p)).toReal =
      Real.log (F 0 (Iic p)).toReal - (∫ s in Ioc 0 t, α s * m s) * p ^ (-θ) := by
    linarith
  rw [← Real.exp_log (hpos t p hp), hlog, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (hpos 0 p hp)]

/-- **The frontier of knowledge converges to a Fréchet distribution.** Let $\theta > 0$ and
$\beta$ be real numbers. For each time $t \in \mathbb{R}$, let $F_t$, the frontier of knowledge,
and $G_t$, the source distribution of insights, be the distribution functions of probability
measures on $(0, \infty)$, with $F_t(q) > 0$ for every $q > 0$, and let $\alpha_t > 0$, so that
ideas whose original component exceeds $z > 0$ arrive at the rate $A_t(z) = \alpha_t z^{-\theta}$.
Suppose that the frontier evolves by
$$
\frac{d}{dt} \ln F_t(q) = -\int_0^\infty A_t\bigl(q/q'^{\beta}\bigr)\, dG_t(q') \qquad (q > 0)
$$
and that $\lim_{q \to \infty} q^{\beta\theta} [1 - G_t(q)] = 0$ for every $t$. At each time the
source distribution has finite $\beta\theta$ moment on $(0,\infty)$. This expresses the finiteness
of the arrival rate in (2) at $q=1$, since $\alpha_t>0$; it does not follow from the tail limit.
Then:

1. for every $t$ and $q > 0$,
   $\frac{d}{dt} \ln F_t(q) = -\alpha_t q^{-\theta} \int_0^\infty x^{\beta\theta}\, dG_t(x)$;
2. if $\lambda_t = \int_{-\infty}^t \alpha_\tau \int_0^\infty x^{\beta\theta} dG_\tau(x)\, d\tau$
   is finite for every $t$ and $\lambda_t \to \infty$ as $t \to \infty$, then
   $\lim_{t \to \infty} F_t(\lambda_t^{1/\theta} q) = e^{-q^{-\theta}}$ for every $q > 0$.

The tail condition on $G_t$, and that $F_t$ and $G_t$ put no mass on $(-\infty, 0]$ and that $G_t$
has total mass $1$, are the source's hypotheses, which the conclusions do not need: the first claim
is an identity between the integrands on $(0, \infty)$, and the second follows from the first by
integration in $t$.

Source: F. J. Buera and E. Oberfield, "The global diffusion of ideas", Econometrica 88 (2020),
83–114 (read in the published article as posted by E. Oberfield), Section 2, the evolution equation
(2), Assumption 1 and Proposition 1 with equation (3), and its proof (pp. 89–90). -/
theorem hasDerivAt_log_frontier_and_tendsto {θ β : ℝ} (hθ : 0 < θ) {F G : ℝ → Measure ℝ}
    {α : ℝ → ℝ} (hF : ∀ t, IsProbabilityMeasure (F t)) (_hF0 : ∀ t, F t (Iic 0) = 0)
    (hpos : ∀ t q, 0 < q → 0 < (F t (Iic q)).toReal)
    (_hG : ∀ t, IsProbabilityMeasure (G t) ∧ G t (Iic 0) = 0) (hα : ∀ t, 0 < α t)
    (_hmoment : ∀ t, IntegrableOn (fun x : ℝ => x ^ (β * θ)) (Ioi 0) (G t))
    (hevol : ∀ t q, 0 < q → HasDerivAt (fun s => Real.log (F s (Iic q)).toReal)
      (-∫ q' in Ioi 0, α t * (q / q' ^ β) ^ (-θ) ∂(G t)) t)
    (_htail : ∀ t, Tendsto (fun q => q ^ (β * θ) * (1 - (G t (Iic q)).toReal)) atTop (𝓝 0)) :
    (∀ t q, 0 < q → HasDerivAt (fun s => Real.log (F s (Iic q)).toReal)
      (-(α t * q ^ (-θ) * ∫ x in Ioi 0, x ^ (β * θ) ∂(G t))) t) ∧
    ((∀ t, knowledgeStock α G β θ t ≠ ∞) →
      Tendsto (fun t => (knowledgeStock α G β θ t).toReal) atTop atTop →
      ∀ q, 0 < q → Tendsto (fun t =>
        (F t (Iic ((knowledgeStock α G β θ t).toReal ^ (1 / θ) * q))).toReal) atTop
          (𝓝 (Real.exp (-q ^ (-θ))))) := by
  refine ⟨fun t q hq => hasDerivAt_log_frontier_of_evolution hevol t hq,
    fun hfin hlim q hq => ?_⟩
  have := hF 0
  set L : ℝ → ℝ := fun t => (knowledgeStock α G β θ t).toReal with hL
  -- `F_0(λ_t^{1/θ} q) → 1`.
  have hscale : Tendsto (fun t => L t ^ (1 / θ) * q) atTop atTop :=
    ((tendsto_rpow_atTop (one_div_pos.2 hθ)).comp hlim).atTop_mul_const hq
  have hF0lim : Tendsto (fun t => (F 0 (Iic (L t ^ (1 / θ) * q))).toReal) atTop (𝓝 1) := by
    have h := (tendsto_measure_Iic_atTop (F 0)).comp hscale
    rw [measure_univ] at h
    exact ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h).congr fun t => by simp
  -- `λ_0 / λ_t → 0`.
  have hratio : Tendsto (fun t => L 0 / L t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlim
  have hexp : Tendsto (fun t => Real.exp (-((1 - L 0 / L t) * q ^ (-θ)))) atTop
      (𝓝 (Real.exp (-q ^ (-θ)))) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).mul_const (q ^ (-θ))).neg.rexp
    simpa only [sub_zero, one_mul] using h
  have hlimit := hF0lim.mul hexp
  rw [one_mul] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop 0, hlim.eventually_gt_atTop 0] with t ht hLt
  have hp : 0 < L t ^ (1 / θ) * q := mul_pos (Real.rpow_pos_of_pos hLt _) hq
  have hpow : (L t ^ (1 / θ) * q) ^ (-θ) = (L t)⁻¹ * q ^ (-θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hLt.le _) hq.le, ← Real.rpow_mul hLt.le,
      show 1 / θ * -θ = -1 by field_simp, Real.rpow_neg_one]
  rw [frontier_eq hpos hα hevol (hfin 0) ht hp, hpow]
  change _ = _ * Real.exp (-((L t - L 0) * ((L t)⁻¹ * q ^ (-θ))))
  congr 3
  field_simp

end Domains.Economics.FrechetFrontier

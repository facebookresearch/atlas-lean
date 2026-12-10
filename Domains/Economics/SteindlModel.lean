/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The Steindl model of random income growth

In the Steindl model of X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of
inequality", *Econometrica* 84(6) (2016), 2071–2111, Section 4.2.3, the logarithm of each
individual's income grows at a constant rate `μ > 0` and is reset to `0` at Poisson rate `δ > 0`.
`IsTransition` defines the transitions of the density of log income from an initial density: the
forward equation `p_t = -μ p_x - δ p` in its integral form along the characteristics
`s ↦ (x + μ s, t + s)`, with the reset flow `δ / μ` as the condition at `x = 0`. In this form a
transition may be discontinuous along a characteristic.

`stationaryDensity_spec` shows that the stationary density is the exponential density
`ζ e^{-ζ x}`, `ζ = δ / μ` (the helper `stationaryDensity`), the only transition that does not
depend on time, and a Pareto density with exponent `ζ` in levels. `transport_iff_forwardEquation`
shows that for a function continuous on the closed quadrant and differentiable inside it, the
transport condition is the forward equation, and that the reset flow makes the inflow at `x = 0`
equal to the reset rate. Its proof follows the characteristics: the forward equation says that
`s ↦ e^{δ s} p(x + μ s, t + s)` has derivative zero.
-/

@[expose] public section

namespace Domains.Economics.SteindlModel

open MeasureTheory Set Real Filter Topology

noncomputable section

/-- **Transitions of the Steindl model.** In the Steindl model, the logarithm $x \ge 0$ of each
individual's income grows at a constant rate $\mu > 0$ and is reset to $0$ at Poisson rate
$\delta > 0$. Given an initial density $p_0$ on $[0, \infty)$, nonnegative and integrable there
with integral $1$, a transition is a function $p$ of $(x, t) \in [0, \infty) \times [0, \infty)$
with values in $[0, \infty)$ such that:

- (initial condition) $p(x, 0) = p_0(x)$ for $x > 0$;
- (reset flow) $p(0, t) = \delta/\mu$ for $t > 0$;
- (transport with decay) for every $(x, t)$ and every $s \ge 0$,
  $p(x + \mu s, t + s) = e^{-\delta s}\, p(x, t)$.

Source: introduced here, for the Steindl special case of the income process of X. Gabaix,
J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6) (2016),
2071–2111 (the published version, the version read): Section 4.2.3, the process (1) with
$\sigma = 0$ and resets to $0$, whose density is stated there to satisfy the Kolmogorov forward
equation (5) with $\sigma = 0$ for $x > 0$. -/
def IsTransition (μ δ : ℝ) (p₀ : ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  0 < μ ∧ 0 < δ ∧
    ((∀ x, 0 ≤ x → 0 ≤ p₀ x) ∧ IntegrableOn p₀ (Ici 0) ∧ ∫ x in Ici 0, p₀ x = 1) ∧
    (∀ x, 0 ≤ x → ∀ t, 0 ≤ t → 0 ≤ p x t) ∧
    (∀ x, 0 < x → p x 0 = p₀ x) ∧
    (∀ t, 0 < t → p 0 t = δ / μ) ∧
    ∀ x, 0 ≤ x → ∀ t, 0 ≤ t → ∀ s, 0 ≤ s → p (x + μ * s) (t + s) = exp (-δ * s) * p x t

-- The stationary density `p∞(x) = ζ e^{-ζ x}` of log income, for the stationary exponent
-- `ζ = δ / μ`.
def stationaryDensity (μ δ x : ℝ) : ℝ := δ / μ * exp (-(δ / μ) * x)

/-! ### The stationary density -/

section Stationary

-- The tail of an exponential density.
private theorem integral_tail {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x in Ici a, c * exp (-c * x) = exp (-c * a) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt (fun x => -exp (-c * x)) (c * exp (-c * x)) x :=
    fun x _ => by
      have := (((hasDerivAt_id' x).const_mul (-c)).exp).neg
      convert this using 1
      ring
  have hint : IntegrableOn (fun x => c * exp (-c * x)) (Ioi a) :=
    (exp_neg_integrableOn_Ioi a hc).const_mul c
  have hlim : Tendsto (fun x => -exp (-c * x)) atTop (𝓝 0) := by
    have h : Tendsto (fun x => exp (-c * x)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      refine this.congr fun x => ?_
      simp only [Function.comp_apply, id, neg_mul]
    simpa using h.neg
  have hcont : ContinuousWithinAt (fun x => -exp (-c * x)) (Ici a) a :=
    (by fun_prop : Continuous fun x => -exp (-c * x)).continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  ring

private theorem stationaryDensity_pos {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (x : ℝ) :
    0 < stationaryDensity μ δ x :=
  mul_pos (div_pos hδ hμ) (exp_pos _)

private theorem integral_stationaryDensity {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (a : ℝ) :
    ∫ x in Ici a, stationaryDensity μ δ x = exp (-(δ / μ) * a) :=
  integral_tail (div_pos hδ hμ) a

-- Along a characteristic, the stationary density decays at the reset rate.
private theorem stationaryDensity_add {μ δ : ℝ} (hμ : 0 < μ) (x s : ℝ) :
    stationaryDensity μ δ (x + μ * s) = exp (-δ * s) * stationaryDensity μ δ x := by
  simp only [stationaryDensity]
  have e : -(δ / μ) * (x + μ * s) = -δ * s + -(δ / μ) * x := by
    field_simp
    ring
  rw [e, exp_add]
  ring

/-- **The stationary density of the Steindl model.** In the Steindl model with growth rate
$\mu > 0$ and reset rate $\delta > 0$, let $\zeta = \delta/\mu$ be its stationary exponent and
$p_\infty(x) = \zeta e^{-\zeta x}$. Then:

1. $p_\infty$ is a density on $[0, \infty)$: it is nonnegative there, integrable, and its integral
   is $1$;
2. the function $p(x, t) = p_\infty(x)$, which does not depend on $t$, is a transition from
   $p_\infty$;
3. it is the only such transition: if $q$ is a function for which $p(x, t) = q(x)$ is a transition
   from $q$, then $q = p_\infty$ on $[0, \infty)$;
4. in levels it is a Pareto density with exponent $\zeta$: for every income level $y \ge 1$, the
   share of log incomes above $\log y$ is $\int_{\log y}^\infty p_\infty(x)\, dx = y^{-\zeta}$.

Source's version: Gabaix, Lasry, Lions and Moll state that the stationary distribution of the
Steindl model is the Pareto distribution $p_\infty(x) = \zeta e^{-\zeta x}$ with
$\zeta = \delta/\mu$, for their forward equation (5) with $\sigma = 0$ for $x > 0$.

Source: X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality",
*Econometrica* 84(6) (2016), 2071–2111 (the published version, the version read): Section 4.2.3. -/
theorem stationaryDensity_spec {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) :
    ((∀ x, 0 ≤ x → 0 ≤ stationaryDensity μ δ x) ∧
        IntegrableOn (stationaryDensity μ δ) (Ici 0) ∧
        ∫ x in Ici 0, stationaryDensity μ δ x = 1) ∧
      IsTransition μ δ (stationaryDensity μ δ) (fun x _ => stationaryDensity μ δ x) ∧
      (∀ q : ℝ → ℝ, IsTransition μ δ q (fun x _ => q x) →
        ∀ x, 0 ≤ x → q x = stationaryDensity μ δ x) ∧
      ∀ y, 1 ≤ y → ∫ x in Ici (log y), stationaryDensity μ δ x = y ^ (-(δ / μ)) := by
  have hint : IntegrableOn (stationaryDensity μ δ) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (exp_neg_integrableOn_Ioi 0 (div_pos hδ hμ)).const_mul (δ / μ)
  have hdens : (∀ x, 0 ≤ x → 0 ≤ stationaryDensity μ δ x) ∧
      IntegrableOn (stationaryDensity μ δ) (Ici 0) ∧ ∫ x in Ici 0, stationaryDensity μ δ x = 1 :=
    ⟨fun x _ => (stationaryDensity_pos hμ hδ x).le, hint, by
      rw [integral_stationaryDensity hμ hδ, mul_zero, exp_zero]⟩
  refine ⟨hdens, ⟨hμ, hδ, hdens, fun x _ _ _ => (stationaryDensity_pos hμ hδ x).le,
      fun _ _ => rfl, fun _ _ => by simp [stationaryDensity],
      fun x _ _ _ s _ => stationaryDensity_add hμ x s⟩, fun q hq x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨-, -, -, -, -, hreset, htrans⟩ := hq
    have h0 : q 0 = δ / μ := hreset 1 one_pos
    have h := htrans 0 le_rfl 0 le_rfl (x / μ) (div_nonneg hx hμ.le)
    simp only [zero_add] at h
    rw [mul_div_cancel₀ x hμ.ne', h0] at h
    rw [h, stationaryDensity]
    have e : -δ * (x / μ) = -(δ / μ) * x := by ring
    rw [e, mul_comm]
  · rw [integral_stationaryDensity hμ hδ, rpow_def_of_pos (zero_lt_one.trans_le hy)]
    congr 1
    ring

end Stationary

/-! ### The forward equation -/

section ForwardEquation

variable {p : ℝ → ℝ → ℝ}

-- The partial derivative in the first variable.
private theorem hasDerivAt_fst {x t : ℝ} (h : DifferentiableAt ℝ (Function.uncurry p) (x, t)) :
    HasDerivAt (fun x' => p x' t) (fderiv ℝ (Function.uncurry p) (x, t) (1, 0)) x := by
  have hγ : HasDerivAt (fun x' : ℝ => (x', t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
  exact h.hasFDerivAt.comp_hasDerivAt x hγ

-- The partial derivative in the second variable.
private theorem hasDerivAt_snd {x t : ℝ} (h : DifferentiableAt ℝ (Function.uncurry p) (x, t)) :
    HasDerivAt (fun t' => p x t') (fderiv ℝ (Function.uncurry p) (x, t) (0, 1)) t := by
  have hγ : HasDerivAt (fun t' : ℝ => (x, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact h.hasFDerivAt.comp_hasDerivAt t hγ

-- The derivative along a characteristic.
private theorem hasDerivAt_char (μ : ℝ) {x t s : ℝ}
    (h : DifferentiableAt ℝ (Function.uncurry p) (x + μ * s, t + s)) :
    HasDerivAt (fun s' => p (x + μ * s') (t + s'))
      (μ * deriv (fun x' => p x' (t + s)) (x + μ * s) +
        deriv (fun t' => p (x + μ * s) t') (t + s)) s := by
  have hγ : HasDerivAt (fun s' : ℝ => (x + μ * s', t + s')) (μ, (1 : ℝ)) s := by
    have h1 : HasDerivAt (fun s' : ℝ => x + μ * s') μ s := by
      simpa using ((hasDerivAt_id' s).const_mul μ).const_add x
    have h2 : HasDerivAt (fun s' : ℝ => t + s') 1 s := (hasDerivAt_id' s).const_add t
    exact h1.prodMk h2
  have hc : HasDerivAt (fun s' => p (x + μ * s') (t + s'))
      (fderiv ℝ (Function.uncurry p) (x + μ * s, t + s) (μ, 1)) s :=
    HasFDerivAt.comp_hasDerivAt (l := Function.uncurry p)
      (f := fun s' : ℝ => (x + μ * s', t + s')) s h.hasFDerivAt hγ
  rw [(hasDerivAt_fst h).deriv, (hasDerivAt_snd h).deriv]
  refine hc.congr_deriv ?_
  have e : ((μ, (1 : ℝ)) : ℝ × ℝ) = μ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]

-- From the interior of the quadrant, the forward equation gives the transport condition.
private theorem transport_of_forwardEquation {μ δ : ℝ} (hμ : 0 < μ)
    (hd : ∀ x, 0 < x → ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry p) (x, t))
    (hpde : ∀ x, 0 < x → ∀ t, 0 < t →
      deriv (fun t' => p x t') t = -μ * deriv (fun x' => p x' t) x - δ * p x t)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) {s : ℝ} (hs : 0 ≤ s) :
    p (x + μ * s) (t + s) = exp (-δ * s) * p x t := by
  set f : ℝ → ℝ := fun s' => exp (δ * s') * p (x + μ * s') (t + s') with hf
  have hderiv : ∀ s', 0 ≤ s' → HasDerivAt f 0 s' := fun s' hs' => by
    have hx' : 0 < x + μ * s' := by nlinarith
    have ht' : 0 < t + s' := by linarith
    have hpd := hd _ hx' _ ht'
    have h1 : HasDerivAt (fun s'' => exp (δ * s'')) (exp (δ * s') * δ) s' := by
      simpa using ((hasDerivAt_id' s').const_mul δ).exp
    have h := h1.mul (hasDerivAt_char μ hpd)
    convert h using 1
    rw [hpde _ hx' _ ht']
    ring
  have hcont : ContinuousOn f (Icc 0 s) := fun s' hs' =>
    (hderiv s' hs'.1).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun s' hs' => (hderiv s' hs'.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩
  simp only [hf, mul_zero, exp_zero, one_mul, add_zero] at hconst
  calc p (x + μ * s) (t + s) = exp (-δ * s) * (exp (δ * s) * p (x + μ * s) (t + s)) := by
        rw [← mul_assoc, ← exp_add, show -δ * s + δ * s = 0 by ring, exp_zero, one_mul]
    _ = exp (-δ * s) * p x t := by rw [hconst]

/-- **The conditions of a transition are the forward equation.** In the Steindl model with growth
rate $\mu > 0$ and reset rate $\delta$, let $p$ be a function of $(x, t)$ that is continuous on
$[0, \infty) \times [0, \infty)$ and differentiable at every $(x, t)$ with $x > 0$ and $t > 0$.
Then:

1. the reset flow $p(0, t) = \delta/\mu$ says that the inflow at $x = 0$, the speed $\mu$ times the
   density, is the rate $\delta$ at which the unit mass is reset: for every $t$,
   $p(0, t) = \delta/\mu$ if and only if $\mu\, p(0, t) = \delta$;
2. the transport condition, $p(x + \mu s, t + s) = e^{-\delta s}\, p(x, t)$ for all $x \ge 0$,
   $t \ge 0$ and $s \ge 0$, is the forward equation $p_t = -\mu p_x - \delta p$ written along
   its characteristics: it holds if and only if
   $\partial_t p(x, t) = -\mu\, \partial_x p(x, t) - \delta\, p(x, t)$ at every $(x, t)$ with
   $x > 0$ and $t > 0$, where $\partial_x p$ and $\partial_t p$ are the derivatives of
   $x \mapsto p(x, t)$ and of $t \mapsto p(x, t)$.

Source's version: Gabaix, Lasry, Lions and Moll state that the density of log income in the
Steindl model satisfies their Kolmogorov forward equation (5) with $\sigma = 0$ for $x > 0$,
$p_t = -\mu p_x - \delta p$, with initial condition $p(x, 0) = p_0(x)$. Derived here: the
equivalence with the transport condition, and the reading of the reset flow.

Source: X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality",
*Econometrica* 84(6) (2016), 2071–2111 (the published version, the version read): Section 3.2,
equation (5), and Section 4.2.3. -/
theorem transport_iff_forwardEquation {μ δ : ℝ} (hμ : 0 < μ)
    (hc : ContinuousOn (Function.uncurry p) (Ici 0 ×ˢ Ici 0))
    (hd : ∀ x, 0 < x → ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry p) (x, t)) :
    (∀ t, p 0 t = δ / μ ↔ μ * p 0 t = δ) ∧
      ((∀ x, 0 ≤ x → ∀ t, 0 ≤ t → ∀ s, 0 ≤ s →
          p (x + μ * s) (t + s) = exp (-δ * s) * p x t) ↔
        ∀ x, 0 < x → ∀ t, 0 < t →
          deriv (fun t' => p x t') t = -μ * deriv (fun x' => p x' t) x - δ * p x t) := by
  refine ⟨fun t => ?_, ⟨fun hT x hx t ht => ?_, fun hpde x hx t ht s hs => ?_⟩⟩
  · rw [eq_div_iff hμ.ne', mul_comm]
  · -- the transport condition holds on a neighbourhood of `s = 0`, backwards too
    have hε : 0 < min (x / μ) t := lt_min (div_pos hx hμ) ht
    have heq : (fun s => p (x + μ * s) (t + s)) =ᶠ[𝓝 0] fun s => exp (-δ * s) * p x t := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hε) hε] with s hs
      rcases le_or_gt 0 s with h0 | h0
      · exact hT x hx.le t ht.le s h0
      · have hxs : 0 ≤ x + μ * s := by
          have := hs.1
          have h1 : -(x / μ) ≤ -min (x / μ) t := neg_le_neg (min_le_left _ _)
          have h2 : -(x / μ) * μ = -x := by field_simp
          nlinarith
        have hts : 0 ≤ t + s := by
          have h1 : -t ≤ -min (x / μ) t := neg_le_neg (min_le_right _ _)
          linarith [hs.1]
        have h := hT (x + μ * s) hxs (t + s) hts (-s) (by linarith)
        have e1 : x + μ * s + μ * -s = x := by ring
        have e2 : t + s + -s = t := by ring
        rw [e1, e2] at h
        rw [h, ← mul_assoc, ← exp_add, show -δ * s + -δ * -s = 0 by ring, exp_zero, one_mul]
    have hpd : DifferentiableAt ℝ (Function.uncurry p) (x + μ * 0, t + 0) := by
      simpa using hd x hx t ht
    have hg := hasDerivAt_char μ hpd
    simp only [mul_zero, add_zero] at hg
    have hh : HasDerivAt (fun s => exp (-δ * s) * p x t) (-δ * p x t) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).const_mul (-δ)).exp).mul_const (p x t)
      simpa using this
    have := hg.unique (hh.congr_of_eventuallyEq heq)
    linarith
  · rcases hs.eq_or_lt with rfl | hs'
    · simp
    -- from the interior, then let the starting point tend to `(x, t)`
    have hint : ∀ ε ∈ Ioo 0 s, p (x + μ * s) (t + s) =
        exp (-δ * (s - ε)) * p (x + μ * ε) (t + ε) := fun ε hε => by
      have h := transport_of_forwardEquation hμ hd hpde (by nlinarith [hε.1] : 0 < x + μ * ε)
        (by linarith [hε.1] : 0 < t + ε) (sub_nonneg.2 hε.2.le)
      have e1 : x + μ * ε + μ * (s - ε) = x + μ * s := by ring
      have e2 : t + ε + (s - ε) = t + s := by ring
      rwa [e1, e2] at h
    have hγ : ContinuousWithinAt (fun ε : ℝ => (x + μ * ε, t + ε)) (Ioi 0) 0 :=
      (by fun_prop : Continuous fun ε : ℝ => (x + μ * ε, t + ε)).continuousWithinAt
    have hmaps : MapsTo (fun ε : ℝ => (x + μ * ε, t + ε)) (Ioi 0) (Ici 0 ×ˢ Ici 0) :=
      fun ε hε => ⟨by
        change (0 : ℝ) ≤ x + μ * ε
        nlinarith [hε.out], by
        change (0 : ℝ) ≤ t + ε
        linarith [hε.out]⟩
    have hpt : ContinuousWithinAt (Function.uncurry p) (Ici 0 ×ˢ Ici 0) (x + μ * 0, t + 0) := by
      simpa using hc (x, t) ⟨hx, ht⟩
    have hlim : Tendsto (fun ε => exp (-δ * (s - ε)) * p (x + μ * ε) (t + ε)) (𝓝[>] 0)
        (𝓝 (exp (-δ * (s - 0)) * p (x + μ * 0) (t + 0))) := by
      have h1 : Tendsto (fun ε : ℝ => exp (-δ * (s - ε))) (𝓝[>] 0) (𝓝 (exp (-δ * (s - 0)))) :=
        ((by fun_prop : Continuous fun ε : ℝ => exp (-δ * (s - ε))).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ => p (x + μ * ε) (t + ε)) (𝓝[>] 0)
          (𝓝 (p (x + μ * 0) (t + 0))) :=
        (ContinuousWithinAt.comp (f := fun ε : ℝ => (x + μ * ε, t + ε)) (x := (0 : ℝ)) hpt hγ
          hmaps).tendsto
      exact h1.mul h2
    have hev : (fun _ : ℝ => p (x + μ * s) (t + s)) =ᶠ[𝓝[>] 0]
        fun ε => exp (-δ * (s - ε)) * p (x + μ * ε) (t + ε) := by
      filter_upwards [Ioo_mem_nhdsGT hs'] with ε hε
      exact hint ε hε
    have := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim hev
    simpa using this

end ForwardEquation

end

end Domains.Economics.SteindlModel

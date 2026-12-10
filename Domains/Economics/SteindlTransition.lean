/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SteindlModel

/-!
# The Steindl transition has a traveling discontinuity

In the Steindl model of X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of
inequality", *Econometrica* 84(6) (2016), 2071–2111, Section 4.2.3, let the economy start from the
stationary density `ζ₀ e^{-ζ₀ x}` of an earlier economy. `transition_travelingDiscontinuity`
shows that the source's formula (23) is a transition (`IsTransition`), that every transition is
given by its two branches off the line `x = μ t`, and that the local exponent
`-∂ₓ log p(x, t)` is `ζ₀` ahead of the line and the stationary exponent `ζ = δ / μ` behind it.

The proof follows the characteristics `s ↦ (x + μ s, t + s)`, along which `x - μ t` is constant: a
point ahead of the line comes from the initial density at `(x - μ t, 0)`, a point behind it from
the reset flow at `(0, t - x / μ)`. On a neighbourhood of a point off the line, every transition is
given by one branch, which gives its local exponent.
-/

@[expose] public section

namespace Domains.Economics.SteindlModel

open MeasureTheory Set Real Filter Topology ProbabilityTheory

noncomputable section

/-- **The Steindl transition has a traveling discontinuity.** In the Steindl model with growth rate
$\mu > 0$ and reset rate $\delta > 0$, let $\zeta = \delta/\mu$, and start from the stationary
density of an earlier economy, $p_0(x) = \zeta_0 e^{-\zeta_0 x}$ for $x \ge 0$, with $\zeta_0 > 0$.
Then:

1. the function
   $$p(x, t) = \begin{cases} \zeta e^{-\zeta x}, & x \le \mu t, \\
   \zeta_0\, e^{-\zeta_0 x + (\zeta_0 - \zeta)\mu t}, & x > \mu t, \end{cases}$$
   is a transition from $p_0$, and every transition $p$ from $p_0$ is given by these branches
   off the line $x = \mu t$: $p(x, t) = \zeta e^{-\zeta x}$ for $0 \le x < \mu t$, and
   $p(x, t) = \zeta_0 e^{-\zeta_0 x + (\zeta_0 - \zeta)\mu t}$ for $x > \mu t$ with $t \ge 0$;
2. for every transition $p$ from $p_0$ and every $x > 0$, $p(x, t) = p_\infty(x)$ for all
   $t > x/\mu$, where $p_\infty(x) = \zeta e^{-\zeta x}$ is the stationary density;
3. the local exponent $-\partial_x \log p(x, t)$ of every transition $p$ from $p_0$ is $\zeta_0$
   for $x > \mu t$ with $t \ge 0$, and $\zeta$ for $0 < x < \mu t$: at a given $x > 0$, it keeps
   the value $\zeta_0$ for $t < x/\mu$ and takes the value $\zeta$ for $t > x/\mu$;
4. for every transition $p$ from $p_0$ and every $t \ge 0$, the local exponent
   $-\partial_x \log p(x, t)$ tends to $\zeta_0$ as $x \to \infty$: the exponent of the far tail
   does not change in finite time.

Source's version: Gabaix, Lasry, Lions and Moll state, as Lemma 1, that the solution of their
forward equation (5) with $\sigma = 0$ from $p_0$ is given by (23), which is the function of item 1,
with the first branch on $x \le \mu t$. They describe the traveling discontinuity after it: at a
given $x$, the local power law exponent does not move before time $x/\mu$ and then jumps to its
stationary value, and the asymptotic exponent does not reach its stationary value in finite time.
The proofs are derived here.

Source: X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality",
*Econometrica* 84(6) (2016), 2071–2111 (the published version, the version read): Section 4.2.3,
Lemma 1 with (23), and the discussion after it of the local power law exponent. -/
theorem transition_travelingDiscontinuity {μ δ ζ₀ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (hζ₀ : 0 < ζ₀) :
    IsTransition μ δ (exponentialPDFReal ζ₀) (fun x t =>
      if x ≤ μ * t then δ / μ * exp (-(δ / μ * x))
      else ζ₀ * exp (-(ζ₀ * x) + (ζ₀ - δ / μ) * μ * t)) ∧
    ∀ p, IsTransition μ δ (exponentialPDFReal ζ₀) p →
      (∀ x t, 0 ≤ x → x < μ * t → p x t = δ / μ * exp (-(δ / μ * x))) ∧
      (∀ x t, 0 ≤ t → μ * t < x → p x t = ζ₀ * exp (-(ζ₀ * x) + (ζ₀ - δ / μ) * μ * t)) ∧
      (∀ x, 0 < x → ∀ t, x / μ < t → p x t = exponentialPDFReal (δ / μ) x) ∧
      ((∀ x t, 0 ≤ t → μ * t < x → -deriv (fun x' => log (p x' t)) x = ζ₀) ∧
        ∀ x t, 0 < x → x < μ * t → -deriv (fun x' => log (p x' t)) x = δ / μ) ∧
      ∀ t, 0 ≤ t → Tendsto (fun x => -deriv (fun x' => log (p x' t)) x) atTop (𝓝 ζ₀) := by
  have hζ : 0 < δ / μ := div_pos hδ hμ
  have hδμ : δ / μ * μ = δ := div_mul_cancel₀ δ hμ.ne'
  -- the exponential density on the nonnegative reals
  have hpdf : ∀ {r x : ℝ}, 0 ≤ x → exponentialPDFReal r x = r * exp (-(r * x)) := fun hx => by
    simp [exponentialPDFReal, gammaPDFReal, hx]
  -- the initial density
  have hdens : (∀ x, 0 ≤ x → 0 ≤ exponentialPDFReal ζ₀ x) ∧
      IntegrableOn (exponentialPDFReal ζ₀) (Ici 0) ∧ ∫ x in Ici 0, exponentialPDFReal ζ₀ x = 1 := by
    simpa only [div_one] using (stationaryDensity_spec (μ := 1) (δ := ζ₀) one_pos hζ₀).1
  refine ⟨⟨hμ, hδ, hdens, fun x _ t _ => ?_, fun x hx => ?_, fun t ht => ?_,
    fun x hx t ht s hs => ?_⟩, fun p hp => ?_⟩
  · -- nonnegativity
    dsimp only
    split_ifs
    · positivity
    · positivity
  · -- the initial condition
    have hx' : ¬ x ≤ 0 := not_le.2 hx
    simp only [mul_zero, add_zero, hx', ↓reduceIte, hpdf hx.le]
  · -- the reset flow
    have h0 : (0 : ℝ) ≤ μ * t := (mul_pos hμ ht).le
    simp only [h0, ↓reduceIte, mul_zero, neg_zero, exp_zero, mul_one]
  · -- the transport condition: `x - μ t` is constant along the characteristic
    dsimp only
    by_cases h : x ≤ μ * t
    · have h' : x + μ * s ≤ μ * (t + s) := by nlinarith
      simp only [h, h', ↓reduceIte]
      have e : -(δ / μ * (x + μ * s)) = -δ * s + -(δ / μ * x) := by
        rw [mul_add, ← mul_assoc, hδμ]
        ring
      rw [e, exp_add]
      ring
    · have h' : ¬ x + μ * s ≤ μ * (t + s) := by
        intro h''
        exact h (by nlinarith)
      simp only [h, h', ↓reduceIte]
      have e : -(ζ₀ * (x + μ * s)) + (ζ₀ - δ / μ) * μ * (t + s) =
          -δ * s + (-(ζ₀ * x) + (ζ₀ - δ / μ) * μ * t) := by
        have : (ζ₀ - δ / μ) * μ * s = ζ₀ * μ * s - δ * s := by
          rw [sub_mul, sub_mul, hδμ]
        linear_combination this
      rw [e, exp_add]
      ring
  -- every transition follows the characteristics back
  obtain ⟨-, -, -, -, hinit, hreset, htrans⟩ := hp
  have hbehind : ∀ x t, 0 ≤ x → x < μ * t → p x t = δ / μ * exp (-(δ / μ * x)) := by
    intro x t hx hxt
    have ht' : 0 < t - x / μ := by
      rw [sub_pos, div_lt_iff₀ hμ]
      linarith
    have h := htrans 0 le_rfl (t - x / μ) ht'.le (x / μ) (div_nonneg hx hμ.le)
    rw [zero_add, mul_div_cancel₀ x hμ.ne', sub_add_cancel, hreset _ ht'] at h
    rw [h]
    have e : -δ * (x / μ) = -(δ / μ * x) := by ring
    rw [e, mul_comm]
  have hahead : ∀ x t, 0 ≤ t → μ * t < x →
      p x t = ζ₀ * exp (-(ζ₀ * x) + (ζ₀ - δ / μ) * μ * t) := by
    intro x t ht hxt
    have hx' : 0 < x - μ * t := sub_pos.2 hxt
    have h := htrans (x - μ * t) hx'.le 0 le_rfl t ht
    rw [sub_add_cancel, zero_add, hinit _ hx', hpdf hx'.le] at h
    rw [h]
    have e : -(ζ₀ * x) + (ζ₀ - δ / μ) * μ * t = -δ * t + -(ζ₀ * (x - μ * t)) := by
      have : (ζ₀ - δ / μ) * μ * t = ζ₀ * μ * t - δ * t := by
        rw [sub_mul, sub_mul, hδμ]
      linear_combination this
    rw [e, exp_add]
    ring
  -- the local exponents, from the branch that holds near the point
  have hexp_ahead : ∀ x t, 0 ≤ t → μ * t < x → -deriv (fun x' => log (p x' t)) x = ζ₀ := by
    intro x t ht hxt
    have hev : (fun x' => log (p x' t)) =ᶠ[𝓝 x]
        fun x' => log ζ₀ + (-(ζ₀ * x') + (ζ₀ - δ / μ) * μ * t) := by
      filter_upwards [lt_mem_nhds hxt] with x' hx'
      rw [hahead x' t ht hx', log_mul hζ₀.ne' (exp_pos _).ne', log_exp]
    have hd : HasDerivAt (fun x' => log ζ₀ + (-(ζ₀ * x') + (ζ₀ - δ / μ) * μ * t)) (-(ζ₀ * 1)) x :=
      (((hasDerivAt_id x).const_mul ζ₀).neg.add_const _).const_add _
    rw [hev.deriv_eq, hd.deriv]
    ring
  have hexp_behind : ∀ x t, 0 < x → x < μ * t → -deriv (fun x' => log (p x' t)) x = δ / μ := by
    intro x t hx hxt
    have hev : (fun x' => log (p x' t)) =ᶠ[𝓝 x] fun x' => log (δ / μ) + -(δ / μ * x') := by
      filter_upwards [Ioo_mem_nhds hx hxt] with x' hx'
      rw [hbehind x' t hx'.1.le hx'.2, log_mul hζ.ne' (exp_pos _).ne', log_exp]
    have hd : HasDerivAt (fun x' => log (δ / μ) + -(δ / μ * x')) (-(δ / μ * 1)) x :=
      ((hasDerivAt_id x).const_mul (δ / μ)).neg.const_add _
    rw [hev.deriv_eq, hd.deriv]
    ring
  refine ⟨hbehind, hahead, fun x hx t ht => ?_, ⟨hexp_ahead, hexp_behind⟩, fun t ht => ?_⟩
  · have hxt : x < μ * t := by
      rw [div_lt_iff₀ hμ] at ht
      linarith
    rw [hbehind x t hx.le hxt, hpdf hx.le]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (μ * t)] with x hx
    exact (hexp_ahead x t ht hx).symm

end

end Domains.Economics.SteindlModel

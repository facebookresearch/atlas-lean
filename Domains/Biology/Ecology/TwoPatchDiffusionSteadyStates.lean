/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Richards growth and unique steady states on a two-patch interval

A population diffuses on $[-L^-, L^+]$ with growth rate $f^-$ on $(-L^-, 0)$ and $f^+$ on
$(0, L^+)$, diffusion rates $d^\pm > 0$, continuity of density and flux at the interface $0$ and
no flux at the ends. De Leenheer, MacDonald and Patel give conditions under which it has a unique
positive steady state: the standing assumptions SA on $f^\pm$ (carrying capacities $K^- < K^+$),
the monotonicity condition $\mathbf M^-$ on $f^-$, and the conditions $\mathbf{C1}^+$ and
$\mathbf{C2}^+$ on the potential $F^+(u) = \frac{1}{d^+}\int_0^u f^+(s)\,ds$. This module proves
their Lemma 5: for Richards growth $f^\pm(u) = r^\pm u\,(1 - (u/K^\pm)^{p^\pm})$, SA,
$\mathbf M^-$ and $\mathbf{C1}^+$ hold, and $\mathbf{C2}^+$ holds for all $K^- \in (0, K^+)$ if and
only if $p^+ \ge 1$.

## Main results

- `richards_uniqueness_conditions`: Lemma 5 of the source, with the four conditions written out.

## Notes

On $(0, K)$ write $z = (u/K)^p \in (0, 1)$, so that $f(u) = r u (1 - z)$,
$f'(u) = r (1 - (p+1) z)$ and $F(u) = \frac{r}{d} u^2 \big(\frac12 - \frac{z}{p+2}\big)$.
Then $(\sqrt F)''$ has the sign of
$2 F F'' - (F')^2 = \big(\frac rd\big)^2 u^2 \frac{p}{p+2}\, z (z - (p+1)) < 0$, and
$F/(F')^2 = \frac{d}{r} \big(\frac12 - \frac{z}{p+2}\big)/(1 - z)^2$, whose second derivative is
$\frac{p z}{u^2} \frac{d}{r(p+2)} \frac{P(z)}{(1 - z)^4}$ with
$P(z) = (p^2 - 1) + (2p^2 + p + 2) z - (p+1) z^2$. For $p \ge 1$, $P > 0$ on $(0, 1)$; for
$p < 1$, $P(z_0) < 0$ at $z_0 = (1 - p^2)/(2(2p^2 + p + 2))$, so the second derivative is
negative at $u_0 = K z_0^{1/p}$.

Not stated here: the source's Lemmas 1 and 2 on the shape of positive solutions, its Theorems 1
and 2 on uniqueness, and that logistic growth therefore has a unique positive steady state.

## References

- P. De Leenheer, J. S. MacDonald and S. Patel, "Unique steady states for population models in a
  heterogeneous environment", Discrete and Continuous Dynamical Systems - B 34 (2026), 275–291,
  doi:10.3934/dcdsb.2025172 (not read); numbering of arXiv:2505.03984v1 (the version read): the
  problem and SA (pp. 1–2), $\mathbf M^-$ (p. 6), $\mathbf{C1}^+$ and $\mathbf{C2}^+$ (p. 7),
  Lemma 5 and its proof (pp. 8–9).
-/

@[expose] public section

namespace Domains.Biology.Ecology.TwoPatchDiffusionSteadyStates

open Real Set Filter Topology

/-- On $[0, \infty)$, Richards growth is a difference of real powers. -/
private theorem richards_eq_of_nonneg {r K p u : ℝ} (hK : 0 < K) (hp : 0 < p) (hu : 0 ≤ u) :
    r * u * (1 - (u / K) ^ p) = r * u - r / K ^ p * u ^ (p + 1) := by
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  rw [Real.div_rpow hu hK.le, Real.rpow_add' hu (by linarith), Real.rpow_one]
  field_simp

/-- The derivative of $v \mapsto (v/K)^p$ at $w > 0$ is $p (w/K)^p / w$. -/
private theorem hasDerivAt_div_rpow {K p w : ℝ} (hK : 0 < K) (hw : 0 < w) :
    HasDerivAt (fun v => (v / K) ^ p) (p * (w / K) ^ p / w) w := by
  have hwK : 0 < w / K := div_pos hw hK
  have h : HasDerivAt (fun v => (v / K) ^ p) (1 / K * p * (w / K) ^ (p - 1)) w := by
    simpa using ((hasDerivAt_id w).div_const K).rpow_const (p := p) (Or.inl hwK.ne')
  convert h using 1
  rw [Real.rpow_sub_one hwK.ne']
  field_simp

/-- The derivative of Richards growth at $w > 0$. -/
private theorem hasDerivAt_richards {r K p w : ℝ} (hK : 0 < K) (hw : 0 < w) :
    HasDerivAt (fun v => r * v * (1 - (v / K) ^ p)) (r * (1 - (p + 1) * (w / K) ^ p)) w := by
  have h1 : HasDerivAt (fun v => r * v) r w := by simpa using (hasDerivAt_id w).const_mul r
  have h2 : HasDerivAt (fun v => 1 - (v / K) ^ p) (-(p * (w / K) ^ p / w)) w :=
    (hasDerivAt_div_rpow (p := p) hK hw).const_sub 1
  convert h1.mul h2 using 1
  field_simp
  ring

/-- The integral of Richards growth from $0$ to $u \ge 0$. -/
private theorem integral_richards {r K p u : ℝ} (hK : 0 < K) (hp : 0 < p) (hu : 0 ≤ u) :
    ∫ s in (0 : ℝ)..u, r * s * (1 - (s / K) ^ p) = r * u ^ 2 * (1 / 2 - (u / K) ^ p / (p + 2)) := by
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  have hcongr : EqOn (fun s => r * s * (1 - (s / K) ^ p))
      (fun s => r * s - r / K ^ p * s ^ (p + 1)) (uIcc 0 u) := by
    intro s hs
    rw [uIcc_of_le hu] at hs
    exact richards_eq_of_nonneg hK hp hs.1
  have hi1 : IntervalIntegrable (fun x : ℝ => r * x) MeasureTheory.volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => r / K ^ p * x ^ (p + 1)) MeasureTheory.volume 0 u :=
    (continuous_const.mul (Real.continuous_rpow_const (by linarith))).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_rpow (Or.inl (by linarith))]
  have h0 : (0 : ℝ) ^ (p + 1 + 1) = 0 := Real.zero_rpow (by linarith)
  have hu2 : u ^ (p + 1 + 1) = u ^ p * u ^ 2 := by
    rw [show p + 1 + 1 = p + 2 by ring, Real.rpow_add' hu (by linarith)]
    norm_cast
  rw [h0, hu2, Real.div_rpow hu hK.le]
  field_simp
  ring

/-- Richards growth is continuous on all of $\mathbb R$. -/
private theorem continuous_richards {r K p : ℝ} (hp : 0 < p) :
    Continuous fun s : ℝ => r * s * (1 - (s / K) ^ p) :=
  (continuous_const.mul continuous_id).mul
    (continuous_const.sub ((Real.continuous_rpow_const hp.le).comp (continuous_id.div_const K)))

/-- The potential $u \mapsto \frac1d \int_0^u f(s)\,ds$ of Richards growth has derivative
$f(w)/d$ at every $w$. -/
private theorem hasDerivAt_potential {r K p d : ℝ} (hp : 0 < p) (w : ℝ) :
    HasDerivAt (fun u => (∫ s in (0 : ℝ)..u, r * s * (1 - (s / K) ^ p)) / d)
      (r * w * (1 - (w / K) ^ p) / d) w :=
  ((continuous_richards hp).integral_hasStrictDerivAt 0 w).hasDerivAt.div_const d

/-- If $f$ has derivative $f'(w)$ on a neighbourhood of $v$ and $f'$ has derivative $f''$ at
$v$, then the second derivative of $f$ at $v$ is $f''$. -/
private theorem deriv_deriv_eq {f f' : ℝ → ℝ} {f'' v : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 v)
    (hf : ∀ w ∈ U, HasDerivAt f (f' w) w) (hf' : HasDerivAt f' f'' v) :
    deriv (deriv f) v = f'' := by
  have h : deriv f =ᶠ[𝓝 v] f' := Filter.eventually_of_mem hU fun w hw => (hf w hw).deriv
  rw [h.deriv_eq]
  exact hf'.deriv

/-- On $(0, K)$, $(u/K)^p$ lies in $(0, 1)$. -/
private theorem div_rpow_mem_Ioo {K p w : ℝ} (hK : 0 < K) (hp : 0 < p) (hw : w ∈ Ioo 0 K) :
    (w / K) ^ p ∈ Ioo 0 1 :=
  ⟨Real.rpow_pos_of_pos (div_pos hw.1 hK) p,
    Real.rpow_lt_one (div_pos hw.1 hK).le ((div_lt_one hK).2 hw.2) hp⟩

/-- The square root of the potential of Richards growth has negative second derivative on
$(0, K)$. -/
private theorem deriv_deriv_sqrt_potential_neg {r K p d v : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hp : 0 < p) (hd : 0 < d) (hv : v ∈ Ioo 0 K) :
    deriv (deriv fun w => √((∫ s in (0 : ℝ)..w, r * s * (1 - (s / K) ^ p)) / d)) v < 0 := by
  set F : ℝ → ℝ := fun u => (∫ s in (0 : ℝ)..u, r * s * (1 - (s / K) ^ p)) / d with hF_def
  have hFval : ∀ w, 0 ≤ w → F w = r / d * w ^ 2 * (1 / 2 - (w / K) ^ p / (p + 2)) := by
    intro w hw
    simp only [hF_def, integral_richards hK hp hw]
    ring
  have hFpos : ∀ w ∈ Ioo 0 K, 0 < F w := by
    intro w hw
    obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hK hp hw
    rw [hFval w hw.1.le]
    have : (w / K) ^ p / (p + 2) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have := hw.1
    positivity
  have h1 : ∀ w ∈ Ioo 0 K, HasDerivAt (fun w => √(F w))
      (r * w * (1 - (w / K) ^ p) / d / (2 * √(F w))) w := fun w hw =>
    (hasDerivAt_potential hp w).sqrt (hFpos w hw).ne'
  have hs : 0 < √(F v) := Real.sqrt_pos.2 (hFpos v hv)
  have h2 := ((hasDerivAt_richards (r := r) (p := p) hK hv.1).div_const d).div
    (((hasDerivAt_potential (r := r) (K := K) (d := d) hp v).sqrt (hFpos v hv).ne').const_mul 2)
    (by positivity)
  rw [deriv_deriv_eq (Ioo_mem_nhds hv.1 hv.2) h1 h2]
  obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hK hp hv
  set z := (v / K) ^ p with hz
  set t := √(F v) with ht
  have htt : t ^ 2 = r / d * v ^ 2 * (1 / 2 - z / (p + 2)) := by
    rw [ht, Real.sq_sqrt (hFpos v hv).le, hFval v hv.1.le]
  have hv0 : 0 < v := hv.1
  have key : (r * (1 - (p + 1) * z) / d * (2 * t) -
      r * v * (1 - z) / d * (2 * (r * v * (1 - z) / d / (2 * t)))) / (2 * t) ^ 2 =
      (r / d) ^ 2 * v ^ 2 * (p / (p + 2)) * z * (z - (p + 1)) / (4 * t ^ 3) := by
    field_simp
    rw [htt]
    field_simp
    ring
  rw [key]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : z * (z - (p + 1)) < 0 := mul_neg_of_pos_of_neg hz0 (by linarith)
  have hc : 0 < (r / d) ^ 2 * v ^ 2 * (p / (p + 2)) := by positivity
  nlinarith

/-- On $(0, K)$, the second derivative of $F/(F')^2$, for the potential $F$ of Richards growth,
in terms of $z = (v/K)^p$. -/
private theorem deriv_deriv_potential_ratio {r K p d v : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hp : 0 < p) (hd : 0 < d) (hv : v ∈ Ioo 0 K) :
    deriv (deriv fun w => (∫ s in (0 : ℝ)..w, r * s * (1 - (s / K) ^ p)) / d /
        deriv (fun u => (∫ s in (0 : ℝ)..u, r * s * (1 - (s / K) ^ p)) / d) w ^ 2) v =
      p * (v / K) ^ p / v ^ 2 * (d / (r * (p + 2))) *
        ((p ^ 2 - 1) + (2 * p ^ 2 + p + 2) * (v / K) ^ p - (p + 1) * ((v / K) ^ p) ^ 2) /
          (1 - (v / K) ^ p) ^ 4 := by
  set F : ℝ → ℝ := fun u => (∫ s in (0 : ℝ)..u, r * s * (1 - (s / K) ^ p)) / d with hF_def
  have hderiv : deriv F = fun w => r * w * (1 - (w / K) ^ p) / d :=
    funext fun w => (hasDerivAt_potential hp w).deriv
  have hFval : ∀ w, 0 ≤ w → F w = r / d * w ^ 2 * (1 / 2 - (w / K) ^ p / (p + 2)) := by
    intro w hw
    simp only [hF_def, integral_richards hK hp hw]
    ring
  set zf : ℝ → ℝ := fun w => (w / K) ^ p with hzf
  -- On `(0, K)` the ratio is a rational function of `zf`.
  set R : ℝ → ℝ := fun w => d / r * (1 / 2 - zf w / (p + 2)) / (1 - zf w) ^ 2 with hR
  have hEq : (fun w => F w / deriv F w ^ 2) =ᶠ[𝓝 v] R := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
    obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hK hp hw
    have hw0 : w ≠ 0 := hw.1.ne'
    have h1z : 1 - zf w ≠ 0 := by simp only [hzf]; linarith
    rw [hderiv, hFval w hw.1.le, hR]
    simp only [hzf] at h1z ⊢
    field_simp
  rw [hEq.deriv.deriv_eq]
  -- First and second derivatives of `R` on `(0, K)`.
  set R' : ℝ → ℝ := fun w =>
    d / (r * (p + 2)) * ((p + 1 - zf w) / (1 - zf w) ^ 3) * (p * zf w / w) with hR'
  have hR1 : ∀ w ∈ Ioo 0 K, HasDerivAt R (R' w) w := by
    intro w hw
    obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hK hp hw
    have hz := hasDerivAt_div_rpow (p := p) hK hw.1
    have hnum := ((hz.div_const (p + 2)).const_sub (1 / 2)).const_mul (d / r)
    have hden := (hz.const_sub 1).fun_pow 2
    have hq := hnum.div hden (pow_ne_zero 2 (by linarith))
    convert hq using 1
    have hw0 : w ≠ 0 := hw.1.ne'
    have h1z : 1 - (w / K) ^ p ≠ 0 := by linarith
    simp only [hR', hzf]
    field_simp
    ring
  have hz := hasDerivAt_div_rpow (p := p) hK hv.1
  obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hK hp hv
  have hv0 : v ≠ 0 := hv.1.ne'
  have h1z : 1 - (v / K) ^ p ≠ 0 := by linarith
  have ha := hz.const_sub (p + 1)
  have hb := (hz.const_sub 1).fun_pow 3
  have he := (hz.const_mul p).div (hasDerivAt_id v) hv0
  have hR2 := ((ha.div hb (pow_ne_zero 3 h1z)).const_mul (d / (r * (p + 2)))).mul he
  rw [deriv_deriv_eq (Ioo_mem_nhds hv.1 hv.2) hR1 hR2]
  simp only [Pi.div_apply, id]
  field_simp
  ring

/-- Richards growth meets conditions 1–3 of the standing assumptions. -/
private theorem richards_standing {r K p : ℝ} (hr : 0 < r) (hK : 0 < K) (hp : 0 < p) :
    ContDiffOn ℝ 1 (fun u => r * u * (1 - (u / K) ^ p)) (Ici 0) ∧
      (fun u => r * u * (1 - (u / K) ^ p)) 0 = 0 ∧
      0 < derivWithin (fun u => r * u * (1 - (u / K) ^ p)) (Ici 0) 0 ∧
      ContDiffOn ℝ 2 (fun u => r * u * (1 - (u / K) ^ p)) (Ioi 0) ∧
      (∀ u ∈ Ioo 0 K, 0 < r * u * (1 - (u / K) ^ p)) ∧ r * K * (1 - (K / K) ^ p) = 0 ∧
      ∀ u, K < u → r * u * (1 - (u / K) ^ p) < 0 := by
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  -- On `[0, ∞)` the function is `g u = r u - r / K ^ p * u ^ (p + 1)`, smooth enough on `ℝ`.
  set g : ℝ → ℝ := fun u => r * u - r / K ^ p * u ^ (p + 1) with hg
  have hfg : EqOn (fun u => r * u * (1 - (u / K) ^ p)) g (Ici 0) := fun u hu =>
    richards_eq_of_nonneg hK hp hu
  have hgC1 : ContDiff ℝ 1 g :=
    (contDiff_const.mul contDiff_id).sub
      (contDiff_const.mul (Real.contDiff_rpow_const_of_le (by norm_num; linarith)))
  have hgd : HasDerivAt g r 0 := by
    have h1 : HasDerivAt (fun u : ℝ => r * u) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have h2 := (Real.hasDerivAt_rpow_const (x := 0) (p := p + 1) (Or.inr (by linarith))).const_mul
      (r / K ^ p)
    rw [show p + 1 - 1 = p by ring, Real.zero_rpow hp.ne', mul_zero, mul_zero] at h2
    have h := h1.fun_sub h2
    rw [sub_zero] at h
    exact h
  refine ⟨hgC1.contDiffOn.congr hfg, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [((hgd.hasDerivWithinAt).congr_of_mem (fun u hu => hfg hu) (mem_Ici.2 le_rfl)).derivWithin
      (uniqueDiffWithinAt_Ici 0)]
    exact hr
  · intro u hu
    have hu' : (u / K) ≠ 0 := (div_pos hu hK).ne'
    exact ((contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_const.sub
      ((Real.contDiffAt_rpow_const_of_ne hu').comp u (contDiffAt_id.div_const K)))).contDiffWithinAt
  · intro u hu
    obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hK hp hu
    have := hu.1
    have : 0 < 1 - (u / K) ^ p := by linarith
    positivity
  · simp [div_self hK.ne']
  · intro u hu
    have h1 : 1 < (u / K) ^ p := Real.one_lt_rpow ((one_lt_div hK).2 hu) hp
    have hu0 : 0 < r * u := by have := hK.trans hu; positivity
    nlinarith

/-- Richards growth has negative derivative at every $u \ge K$. -/
private theorem deriv_richards_neg {r K p u : ℝ} (hr : 0 < r) (hK : 0 < K) (hp : 0 < p)
    (hu : K ≤ u) : deriv (fun u => r * u * (1 - (u / K) ^ p)) u < 0 := by
  rw [(hasDerivAt_richards (r := r) (p := p) hK (hK.trans_le hu)).deriv]
  have h1 : 1 ≤ (u / K) ^ p := Real.one_le_rpow ((one_le_div hK).2 hu) hp.le
  have : 1 - (p + 1) * (u / K) ^ p < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hr this

/-- **Richards growth and the conditions for unique two-patch steady states.** Let $r^\pm > 0$,
$p^\pm > 0$, $0 < K^- < K^+$ and $d^+ > 0$, let $f^\pm(u) = r^\pm u\,(1 - (u/K^\pm)^{p^\pm})$ for
$u \ge 0$ (Richards growth, logistic growth for $p^\pm = 1$), and let
$F^+(u) = \frac{1}{d^+} \int_0^u f^+(s)\,ds$. Then:

1. every function $f(u) = r u\,(1 - (u/K)^p)$ with real $r, K, p > 0$, in particular $f^-$ and
   $f^+$, is continuously differentiable on $[0, \infty)$, with $f(0) = 0$ and right derivative
   $f'(0) > 0$, twice continuously differentiable on $(0, \infty)$, positive on $(0, K)$, zero at
   $K$ and negative on $(K, \infty)$;
2. $(f^-)'(u) < 0$ for every $u \in [K^-, K^+]$;
3. for every $\kappa \in (0, K^+)$, $(\sqrt{F^+})''(u) \le 0$ for every $u \in (\kappa, K^+)$;
4. $\big(F^+/((F^+)')^2\big)''(u) \ge 0$ for every $\kappa \in (0, K^+)$ and every
   $u \in (\kappa, K^+)$ if and only if $p^+ \ge 1$.

Here $(u/K)^p$ is the real power of $u/K \ge 0$, and the derivatives at points of
$(0, \infty)$ are the ordinary ones.

Source: De Leenheer, MacDonald and Patel (2026), Lemma 5 (p. 8 of arXiv:2505.03984v1): for
$f^\pm$ of this form with $K^- < K^+$, the standing assumptions SA hold (item 1, with $K^- < K^+$
SA's last condition), $\mathbf M^-$ holds (item 2), $\mathbf{C1}^+$ holds for all $K^-$ in
$(0, K^+)$ (item 3), and $\mathbf{C2}^+$ holds for all $K^-$ in $(0, K^+)$ if and only if
$p^+ \ge 1$ (item 4), with SA, $\mathbf M^-$, $\mathbf{C1}^+$ and $\mathbf{C2}^+$ as defined there
(pp. 2, 6 and 7). -/
theorem richards_uniqueness_conditions {rm Km pm rp Kp pp dp : ℝ}
    (hrm : 0 < rm) (hKm : 0 < Km) (hpm : 0 < pm) (hrp : 0 < rp) (hK : Km < Kp)
    (hpp : 0 < pp) (hdp : 0 < dp) :
    let Fp : ℝ → ℝ := fun u => (∫ s in (0 : ℝ)..u, rp * s * (1 - (s / Kp) ^ pp)) / dp
    (∀ r K p : ℝ, 0 < r → 0 < K → 0 < p →
      ContDiffOn ℝ 1 (fun u => r * u * (1 - (u / K) ^ p)) (Ici 0) ∧
        (fun u => r * u * (1 - (u / K) ^ p)) 0 = 0 ∧
        0 < derivWithin (fun u => r * u * (1 - (u / K) ^ p)) (Ici 0) 0 ∧
        ContDiffOn ℝ 2 (fun u => r * u * (1 - (u / K) ^ p)) (Ioi 0) ∧
        (∀ u ∈ Ioo 0 K, 0 < r * u * (1 - (u / K) ^ p)) ∧ r * K * (1 - (K / K) ^ p) = 0 ∧
        ∀ u, K < u → r * u * (1 - (u / K) ^ p) < 0) ∧
    (∀ u ∈ Icc Km Kp, deriv (fun u => rm * u * (1 - (u / Km) ^ pm)) u < 0) ∧
    (∀ κ ∈ Ioo 0 Kp, ∀ u ∈ Ioo κ Kp, deriv (deriv fun v => √(Fp v)) u ≤ 0) ∧
    ((∀ κ ∈ Ioo 0 Kp, ∀ u ∈ Ioo κ Kp, 0 ≤ deriv (deriv fun v => Fp v / deriv Fp v ^ 2) u) ↔
      1 ≤ pp) := by
  intro Fp
  have hKp : 0 < Kp := hKm.trans hK
  refine ⟨fun r K p hr hK hp => richards_standing hr hK hp,
    fun u hu => deriv_richards_neg hrm hKm hpm hu.1,
    fun κ hκ u hu => (deriv_deriv_sqrt_potential_neg hrp hKp hpp hdp
      ⟨hκ.1.trans hu.1, hu.2⟩).le, ?_⟩
  -- The sign of the second derivative is that of
  -- `P z = (p² - 1) + (2p² + p + 2) z - (p + 1) z²` at `z = (u / K⁺) ^ p`.
  have hformula : ∀ u ∈ Ioo 0 Kp, deriv (deriv fun v => Fp v / deriv Fp v ^ 2) u =
      pp * (u / Kp) ^ pp / u ^ 2 * (dp / (rp * (pp + 2))) *
        ((pp ^ 2 - 1) + (2 * pp ^ 2 + pp + 2) * (u / Kp) ^ pp - (pp + 1) * ((u / Kp) ^ pp) ^ 2) /
          (1 - (u / Kp) ^ pp) ^ 4 := fun u hu =>
    deriv_deriv_potential_ratio hrp hKp hpp hdp hu
  constructor
  · intro hC2
    by_contra hlt
    push Not at hlt
    -- A point `u₀ ∈ (0, K⁺)` where `P ((u₀ / K⁺) ^ p) < 0`.
    set z₀ : ℝ := (1 - pp ^ 2) / (2 * (2 * pp ^ 2 + pp + 2)) with hz₀
    have hden : 0 < 2 * (2 * pp ^ 2 + pp + 2) := by positivity
    have hz₀0 : 0 < z₀ := div_pos (by nlinarith) hden
    have hz₀1 : z₀ < 1 := by rw [hz₀, div_lt_one hden]; nlinarith
    set u₀ : ℝ := Kp * z₀ ^ pp⁻¹ with hu₀
    have hw0 : 0 < z₀ ^ pp⁻¹ := Real.rpow_pos_of_pos hz₀0 _
    have hw1 : z₀ ^ pp⁻¹ < 1 := Real.rpow_lt_one hz₀0.le hz₀1 (inv_pos.2 hpp)
    have hu₀mem : u₀ ∈ Ioo 0 Kp := ⟨by positivity, by
      rw [hu₀]; nlinarith⟩
    have hzu : (u₀ / Kp) ^ pp = z₀ := by
      rw [hu₀, mul_div_cancel_left₀ _ hKp.ne', Real.rpow_inv_rpow hz₀0.le hpp.ne']
    have hneg := hC2 (u₀ / 2) ⟨by linarith [hu₀mem.1], by linarith [hu₀mem.2]⟩ u₀
      ⟨by linarith [hu₀mem.1], hu₀mem.2⟩
    rw [hformula u₀ hu₀mem, hzu] at hneg
    have hP : (pp ^ 2 - 1) + (2 * pp ^ 2 + pp + 2) * z₀ - (pp + 1) * z₀ ^ 2 < 0 := by
      have h1 : (2 * pp ^ 2 + pp + 2) * z₀ = (1 - pp ^ 2) / 2 := by
        rw [hz₀]; field_simp
      have h2 : 0 ≤ (pp + 1) * z₀ ^ 2 := by positivity
      nlinarith
    have hc : 0 < pp * z₀ / u₀ ^ 2 * (dp / (rp * (pp + 2))) := by
      have := hu₀mem.1
      positivity
    have h4 : 0 < (1 - z₀) ^ 4 := by have : 0 < 1 - z₀ := by linarith
                                     positivity
    have : pp * z₀ / u₀ ^ 2 * (dp / (rp * (pp + 2))) *
        ((pp ^ 2 - 1) + (2 * pp ^ 2 + pp + 2) * z₀ - (pp + 1) * z₀ ^ 2) / (1 - z₀) ^ 4 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hP) h4
    linarith
  · intro hp1 κ hκ u hu
    have hu' : u ∈ Ioo 0 Kp := ⟨hκ.1.trans hu.1, hu.2⟩
    rw [hformula u hu']
    obtain ⟨hz0, hz1⟩ := div_rpow_mem_Ioo hKp hpp hu'
    set z := (u / Kp) ^ pp
    have hP : 0 ≤ (pp ^ 2 - 1) + (2 * pp ^ 2 + pp + 2) * z - (pp + 1) * z ^ 2 := by
      have hz2 : z ^ 2 ≤ z := by nlinarith
      have h1 : (pp + 1) * z ^ 2 ≤ (pp + 1) * z := mul_le_mul_of_nonneg_left hz2 (by linarith)
      nlinarith
    have := hu'.1
    have : 0 < 1 - z := by linarith
    positivity

end Domains.Biology.Ecology.TwoPatchDiffusionSteadyStates

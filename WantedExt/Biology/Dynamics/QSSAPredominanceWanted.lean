/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Predominance of the standard QSSA and the Van Slyke–Cullen constant

For the Michaelis–Menten mechanism, the slow manifold is trapped between the $c$-nullcline
$\gamma_c$ and the improved quasi-steady-state curve $\gamma$ (`improvedQSSCurve`), which gives
two-sided bounds on the substrate rate and recovers the Reich–Sel'kov condition
$e_0 \ll K_M$ for the accuracy of the standard quasi-steady-state approximation. The
slow-product curve $\gamma_{SP}$ (`slowProductQSSCurve`) traps it too when $e_0 < 8K_S$, and it
lies above $\gamma_c$ at low substrate exactly when $e_0 > K = k_2/k_1$, the Van Slyke–Cullen
constant. So the standard approximation is the predominant one only under the stronger condition
$e_0 \ll K$.

## References

* K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
  reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
  Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; sections as in
  arXiv:2501.06406v2.
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.QSSAPredominanceWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- The equilibrium constant $K_S = k_{-1}/k_1$ of the Michaelis–Menten mechanism. -/
noncomputable def equilibriumConstant (k₁ kb : ℝ) : ℝ :=
  kb / k₁

/-- The Van Slyke–Cullen constant $K = k_2/k_1$ of the Michaelis–Menten mechanism.

Source: K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; numbering as in
arXiv:2501.06406v2, Section 1 (the constants of the mechanism). -/
noncomputable def vanSlykeCullenConstant (k₁ k₂ : ℝ) : ℝ :=
  k₂ / k₁

/-- The $s$-nullcline $\gamma_s(s) = e_0 s / (K_S + s)$ of the Michaelis–Menten phase plane. -/
noncomputable def sNullcline (k₁ kb e₀ s : ℝ) : ℝ :=
  e₀ * s / (equilibriumConstant k₁ kb + s)

/-- The improved quasi-steady-state curve
$$\gamma(s) = \frac{e_0 s}{K_S + s} -
\frac{k_2 e_0 s (K_M + s)}{k_1 (K_S + s)\bigl(K_M e_0 + (K_M + s)^2\bigr)},$$
the lower fence of the anti-funnel that traps the slow manifold.

Source: K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; numbering as in
arXiv:2501.06406v2, Section 4, the curve $\gamma$ bounding the trapping region $\Gamma_0$. -/
noncomputable def improvedQSSCurve (k₁ kb k₂ e₀ s : ℝ) : ℝ :=
  sNullcline k₁ kb e₀ s -
    k₂ * e₀ * s * (michaelisConstant k₁ kb k₂ + s) /
      (k₁ * (equilibriumConstant k₁ kb + s) *
        (michaelisConstant k₁ kb k₂ * e₀ + (michaelisConstant k₁ kb k₂ + s) ^ 2))

/-- The improved quasi-steady-state rate
$$-\frac{k_2 e_0 s (K_M + s)}{K_M e_0 + (K_M + s)^2},$$
the substrate rate on the curve `improvedQSSCurve`.

Source: K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; numbering as in
arXiv:2501.06406v2, Section 4, the improved quasi-steady-state reduction of $\dot s$. -/
noncomputable def improvedQSSRate (k₁ kb k₂ e₀ s : ℝ) : ℝ :=
  -(k₂ * e₀ * s * (michaelisConstant k₁ kb k₂ + s)) /
    (michaelisConstant k₁ kb k₂ * e₀ + (michaelisConstant k₁ kb k₂ + s) ^ 2)

/-- The slow-product quasi-steady-state curve
$$\gamma_{SP}(s) = \frac{e_0 s}{K_S + s} - \frac{k_2 e_0 s}{k_1\bigl(K_S e_0 + (K_S + s)^2\bigr)}.$$

Source: K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; numbering as in
arXiv:2501.06406v2, Section 5, the slow-product quasi-steady-state curve. -/
noncomputable def slowProductQSSCurve (k₁ kb k₂ e₀ s : ℝ) : ℝ :=
  sNullcline k₁ kb e₀ s -
    k₂ * e₀ * s / (k₁ * (equilibriumConstant k₁ kb * e₀ + (equilibriumConstant k₁ kb + s) ^ 2))

/-- The substrate concentration $s^{*} = (k_{-1}/k_2)(e_0 - K)$ at which the slow-product curve
meets the $c$-nullcline.

Source: K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; numbering as in
arXiv:2501.06406v2, Section 5, the intersection $s^{*}$ of $\gamma_{SP}$ and $\gamma_c$. -/
noncomputable def slowProductIntersection (k₁ kb k₂ e₀ : ℝ) : ℝ :=
  kb / k₂ * (e₀ - vanSlykeCullenConstant k₁ k₂)

/-- **Predominance of the standard QSSA and the Van Slyke–Cullen constant.** Let $k_1, k_{-1},
k_2, e_0, s_0 > 0$, and let $(s, c, e, p)$ be a solution of the Michaelis–Menten mass-action
system (`IsSolution`) with $s(0) = s_0$, $c(0) = 0$, $e(0) = e_0$ and $p(0) = 0$. Write
$K_S = k_{-1}/k_1$, $K = k_2/k_1$ and $K_M = K_S + K$, let $\gamma_c(s) = e_0 s/(K_M + s)$ be the
$c$-nullcline (`qssComplex`), $\gamma$ the improved curve (`improvedQSSCurve`), $\gamma_{SP}$ the
slow-product curve (`slowProductQSSCurve`) and $s^{*}$ their intersection
(`slowProductIntersection`). Then:

1. **(Trapping, Theorem 2.)** The region $\Gamma_0$ between $\gamma_c$ and $\gamma$ is positively
   invariant: $\gamma_c(s) < \gamma(s)$ for $s > 0$, and if $\gamma_c(s(t_0)) \le c(t_0) \le
   \gamma(s(t_0))$ at some $t_0 \ge 0$, the same holds for every $t \ge t_0$. Every trajectory
   enters it: there is $t_{\mathrm{cross}} > 0$ with
   $\gamma_c(s(t)) \le c(t) \le \gamma(s(t))$ for all $t \ge t_{\mathrm{cross}}$.
2. **(Substrate bounds, Proposition 2.)** For every $t \ge t_{\mathrm{cross}}$,
   $$-\frac{k_2 e_0 s}{K_M + s} \le \dot s \le
   -\frac{k_2 e_0 s (K_M + s)}{K_M e_0 + (K_M + s)^2},$$
   with $s = s(t)$: the standard rate (`mmRate`) and the improved rate (`improvedQSSRate`).
3. **(Reich–Sel'kov accuracy.)** The two bounds differ by the factor
   $1 + K_M e_0/(K_M + s)^2$, so the standard rate is accurate wherever
   $K_M e_0 \ll (K_M + s)^2$. In particular, for every $\eta > 0$ there is $\rho > 0$ such that
   whenever $\max\{K_M, e_0\} \le \rho\,x$, the improved rate scaled by $1 + \eta$ is at most the
   standard rate: $(1 + \eta)\,\dot s_{\gamma}(x) \le -k_2 e_0 x/(K_M + x)$. Both rates being
   negative, this and item 2 put the two within a factor $1 + \eta$ of each other, whatever the
   value of $e_0/K_M$.
4. **(Slow-product trapping, Theorems 3 and 4.)** If $e_0 < 8K_S$, then the region
   $\Gamma_{SP}$ between $\gamma_{SP}$ and $\gamma$ is positively invariant and every trajectory
   enters it: there is $t_{\mathrm{sp}} > 0$ with $\gamma_{SP}(s(t)) \le c(t) \le \gamma(s(t))$
   for all $t \ge t_{\mathrm{sp}}$.
5. **(Predominance, Section 5.1.)** $s^{*} > 0$ if and only if $e_0 > K$, and then
   $\gamma_c(s) \le \gamma_{SP}(s) \le \gamma(s)$ for $0 \le s \le s^{*}$, so at low substrate
   the slow-product curve is the better approximation of the slow manifold; whereas if
   $e_0 < K$, then $\gamma_{SP}(s) \le \gamma_c(s)$ for every $s \ge 0$. The comparison of the
   slopes at the origin is the same: $\gamma_c'(0) < \gamma_{SP}'(0)$ if and only if $e_0 > K$.

So the Reich–Sel'kov condition $e_0 \ll K_M$ controls the accuracy of the standard
approximation, while its predominance over the slow-product one needs $e_0 \ll K$.

The source's Theorems 2 and 4 state that $\Gamma_0$ and $\Gamma_{SP}$ are narrowing anti-funnels
containing a unique slow manifold $S_0^{\varepsilon}$. That conclusion is not stated here: the
repository has no Fenichel slow manifold, and the anti-funnel theorem of Hubbard and West, which
the source quotes, is not in it either. What is stated is the positive invariance and the
crossing, which the source proves directly and which give the bounds of item 2.

Source: K. Srivastava, J. Eilertsen, V. Booth and S. Schnell, "Accuracy versus predominance:
reassessing the validity of the quasi-steady-state approximation", *Bulletin of Mathematical
Biology* 87 (2025), 73, https://doi.org/10.1007/s11538-025-01451-z; numbering as in
arXiv:2501.06406v2, Section 4 (Theorem 2, Proposition 2 and the bound rewritten with
$\varphi(s) = K_M e_0/(K_M + s)^2$), Section 5 (the slow-product curve, its intersection with the
$c$-nullcline, Theorems 3 and 4) and Section 5.1. -/
public theorem_wanted sQSSA_predominance (k₁ kb k₂ e₀ s₀ : ℝ) (hk₁ : 0 < k₁) (hkb : 0 < kb)
    (hk₂ : 0 < k₂) (he₀ : 0 < e₀) (hs₀ : 0 < s₀) (s c e p : ℝ → ℝ)
    (hsol : IsSolution k₁ kb k₂ s c e p)
    (hs0 : s 0 = s₀) (hc0 : c 0 = 0) (he0 : e 0 = e₀) (hp0 : p 0 = 0) :
    let KS := equilibriumConstant k₁ kb
    let K := vanSlykeCullenConstant k₁ k₂
    let KM := michaelisConstant k₁ kb k₂
    let γc : ℝ → ℝ := qssComplex k₁ kb k₂ e₀
    let γ : ℝ → ℝ := improvedQSSCurve k₁ kb k₂ e₀
    let γSP : ℝ → ℝ := slowProductQSSCurve k₁ kb k₂ e₀
    let s' := slowProductIntersection k₁ kb k₂ e₀
    ((∀ x > 0, γc x < γ x) ∧
      (∀ t₀ ≥ 0, γc (s t₀) ≤ c t₀ → c t₀ ≤ γ (s t₀) →
        ∀ t ≥ t₀, γc (s t) ≤ c t ∧ c t ≤ γ (s t)) ∧
      ∃ tcross > 0, ∀ t ≥ tcross, γc (s t) ≤ c t ∧ c t ≤ γ (s t)) ∧
    (∀ tcross > 0, (∀ t ≥ tcross, γc (s t) ≤ c t ∧ c t ≤ γ (s t)) →
      ∀ t ≥ tcross, -mmRate (k₂ * e₀) KM (s t) ≤ substrateRate k₁ kb (s t) (c t) (e t) ∧
        substrateRate k₁ kb (s t) (c t) (e t) ≤ improvedQSSRate k₁ kb k₂ e₀ (s t)) ∧
    (∀ x > 0, improvedQSSRate k₁ kb k₂ e₀ x * (1 + KM * e₀ / (KM + x) ^ 2) =
      -mmRate (k₂ * e₀) KM x) ∧
    (∀ η > 0, ∃ ρ > 0, ∀ x > 0, max KM e₀ ≤ ρ * x →
      (1 + η) * improvedQSSRate k₁ kb k₂ e₀ x ≤ -mmRate (k₂ * e₀) KM x) ∧
    (e₀ < 8 * KS →
      (∀ t₀ ≥ 0, γSP (s t₀) ≤ c t₀ → c t₀ ≤ γ (s t₀) →
        ∀ t ≥ t₀, γSP (s t) ≤ c t ∧ c t ≤ γ (s t)) ∧
      ∃ tsp > 0, ∀ t ≥ tsp, γSP (s t) ≤ c t ∧ c t ≤ γ (s t)) ∧
    ((0 < s' ↔ K < e₀) ∧
      (K < e₀ → ∀ x ∈ Set.Icc 0 s', γc x ≤ γSP x ∧ γSP x ≤ γ x) ∧
      (e₀ < K → ∀ x ≥ 0, γSP x ≤ γc x) ∧
      (deriv γc 0 < deriv γSP 0 ↔ K < e₀))

end WantedExt.Biology.Dynamics.QSSAPredominanceWanted

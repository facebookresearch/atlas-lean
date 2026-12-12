/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter
open scoped Topology

namespace WantedExt.Physics

-- The real `2` is written as a cast of the natural number `2`: a real numeral `2` elaborates
-- through `instOfNatAtLeastTwo`, whose proof argument Lean abstracts into a private auxiliary
-- lemma of this definition, and its name changes whenever the definition moves.
public noncomputable def firstOrderTransitionKernel (t x : ℝ) : ℝ :=
  t ^ 2 * Real.sinc (x * t / ((2 : ℕ) : ℝ)) ^ 2

/-- **Long-time limit of the first-order transition probability.**
For real $t>0$ and $x\in\mathbb R$, put $F_t(x)=t^2\operatorname{sinc}^2(xt/2)$,
where $\operatorname{sinc}(u)=\sin(u)/u$ for $u\ne0$ and $\operatorname{sinc}(0)=1$.
Then $F_t(x)=|\int_0^t e^{ixs}\,ds|^2$. In particular, $F_t(0)=t^2$ and
$F_t(x)=\sin^2(xt/2)/(x/2)^2$ for $x\ne0$. Its total mass is $\int_{\mathbb R}F_t(x)\,dx=2\pi t$.
For every Lebesgue-integrable $g:\mathbb R\to\mathbb R$ and every point $\omega_0$
at which $g$ is continuous,
$t^{-1}\int_{\mathbb R}g(\omega)F_t(\omega-\omega_0)\,d\omega\to2\pi g(\omega_0)$ as $t\to+\infty$.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§9–5 and 9–6, Eqs. (9.51)–(9.55), for the perturbative
line shape and the physical intensity average.
[Official edition](https://www.feynmanlectures.caltech.edu/III_09.html#Ch9-S6).

Source: C. Heil, *Approximate Identities*, §1.5.2 (the Fejér kernel) and §1.5.4, p. 45,
the extension after Theorem 1.58, for the pointwise limit on the real line.
[Author's notes](https://people.math.gatech.edu/~heil/7338/fall09/approxid.pdf). -/
public theorem_wanted firstOrderTransitionProbability_longTime :
    (∀ (t : ℝ), 0 < t →
      (∀ (x : ℝ), firstOrderTransitionKernel t x =
        ‖∫ s in (0 : ℝ)..t, Complex.exp (Complex.I * ((x * s : ℝ) : ℂ))‖ ^ 2) ∧
      firstOrderTransitionKernel t 0 = t ^ 2 ∧
      (∀ (x : ℝ), x ≠ 0 → firstOrderTransitionKernel t x =
        Real.sin (x * t / 2) ^ 2 / (x / 2) ^ 2) ∧
      (∫ x : ℝ, firstOrderTransitionKernel t x) = 2 * Real.pi * t) ∧
    (∀ (g : ℝ → ℝ) (ω₀ : ℝ), Integrable g volume → ContinuousAt g ω₀ →
      Tendsto (fun t : ℝ => (1 / t) * ∫ ω : ℝ, g ω * firstOrderTransitionKernel t (ω - ω₀))
        atTop (𝓝 (2 * Real.pi * g ω₀)))

end WantedExt.Physics

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Haldane's cline in a symmetric step environment (wanted statement)

Selection that favours an allele with coefficient `s` on one side of a sharp boundary and
disfavours it with coefficient `s` on the other, balanced against migration with displacement
variance `m`, maintains an equilibrium cline: a frequency profile that rises from `0` far on the
disfavoured side to `1` far on the favoured side. Haldane found it in closed form, through
`Real.tanh` and `Real.artanh`, with frequency `1 / 2` on the boundary (*The theory of a cline*,
pp. 282–283, his (4)–(6)), and Felsenstein derives its slope `√(s / (3m))` there (§IV.11,
(IV-71)). The statement below takes the profile as a function `p : ℝ → ℝ` given by its defining
equations and states each condition of a cline with Mathlib's `deriv` and `Filter.Tendsto`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace WantedExt.Biology.HaldaneSymmetricStepClineWanted

/-- **Haldane's cline in a symmetric step environment.** Let $s > 0$ and $m > 0$: along the line,
selection on an allele has coefficient $s(x) = s$ for $x > 0$ and $s(x) = -s$ for $x < 0$, and
migration displaces individuals by a random amount of variance $m$. Let
$p : \mathbb R \to \mathbb R$ be the function with $p(0) = \frac12$,
$$p(x) = -\frac12 + \frac32 \tanh^2\Bigl(\sqrt{s/(2m)}\,x + \tanh^{-1}\sqrt{2/3}\Bigr)$$
for $x > 0$, and $p(x) = 1 - p(-x)$ for $x < 0$. Then $p$ is a cline:

- $0 < p(x) < 1$ for every real $x$;
- $p$ is differentiable at every point, and $p$ and its derivative $p'$ are continuous at $0$;
- at every $x \ne 0$ the derivative $p'$ is differentiable, and
  $\frac m2\,p''(x) + s(x)\,p(x)\,(1 - p(x)) = 0$;
- $p(x) \to 0$ and $p'(x) \to 0$ as $x \to -\infty$, and $p(x) \to 1$ and $p'(x) \to 0$ as
  $x \to \infty$.

Its slope at the center is $p'(0) = (s/(3m))^{1/2}$.

Source: [J. B. S. Haldane, *The theory of a cline* ("Theory of a cline in the absence of
interbreeding", pp. 282–283, (4)–(6), and pp. 278 and 280)][haldane1948cline], for the equation,
the cline on both sides of the boundary and the conditions that define a cline; [J. Felsenstein,
*Theoretical Evolutionary Genetics* (§IV.11, pp. 204–207, (IV-61) and
(IV-63)–(IV-71))][felsenstein2019teg], for the equation in this form, the cline for $x > 0$ with its
reflection for $x < 0$, and the slope at the center. Haldane's $K$ and $k$ are both $s$ here. His
(4) measures length in units of the displacement's standard deviation across the boundary, and in
(6) he writes $m^2$ for the expected squared migration distance, the displacement across the
boundary having variance $m^2/2$, so his $m^2$ is $2m$ here. -/
theorem_wanted haldane_symmetric_step_cline (s m : ℝ) (hs : 0 < s) (hm : 0 < m) (p : ℝ → ℝ)
    (hp0 : p 0 = 1 / 2)
    (hpos : ∀ x, 0 < x →
      p x = -1 / 2 + 3 / 2 * Real.tanh (√(s / (2 * m)) * x + Real.artanh √(2 / 3)) ^ 2)
    (hneg : ∀ x, x < 0 → p x = 1 - p (-x)) :
    (∀ x, 0 < p x ∧ p x < 1) ∧
    Differentiable ℝ p ∧ ContinuousAt p 0 ∧ ContinuousAt (deriv p) 0 ∧
    (∀ x, 0 < x → DifferentiableAt ℝ (deriv p) x ∧
      m / 2 * deriv (deriv p) x + s * p x * (1 - p x) = 0) ∧
    (∀ x, x < 0 → DifferentiableAt ℝ (deriv p) x ∧
      m / 2 * deriv (deriv p) x - s * p x * (1 - p x) = 0) ∧
    Tendsto p atBot (𝓝 0) ∧ Tendsto (deriv p) atBot (𝓝 0) ∧
    Tendsto p atTop (𝓝 1) ∧ Tendsto (deriv p) atTop (𝓝 0) ∧
    deriv p 0 = √(s / (3 * m))

end WantedExt.Biology.HaldaneSymmetricStepClineWanted

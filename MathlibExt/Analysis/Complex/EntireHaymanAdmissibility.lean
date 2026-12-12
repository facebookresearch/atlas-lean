/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HaymanAdmissibility

/-!
# Hayman admissibility for entire functions

This file defines the infinite-radius case of Hayman admissibility, using the same auxiliary
functions as the finite-radius predicate. The locality and decay conditions are uniform in the
angle on their respective arcs as the real radius tends to infinity.
-/

@[expose] public section

namespace MetaMathlibExt

open Filter

/-- **Hayman admissibility for entire functions.** A function $G:\mathbb C\to\mathbb C$ is
entire Hayman admissible if it is complex analytic everywhere and there are a real $R_0>0$ and
a real cutoff $\delta$ such that, for every real $r>R_0$, $G(r)$ is positive real and
$0<\delta(r)<\pi$. Write $a(r)$ and $b(r)$ for the linked Hayman auxiliary functions.

As $r$ tends to $+\infty$, both $a(r)$ and $b(r)$ tend to $+\infty$. For every real
$\epsilon>0$ and all sufficiently large real $r$, the following two bounds hold:

- For every real $\theta$ with $|\theta|\le\delta(r)$, the complex quotient
  $G(re^{i\theta})/(G(r)e^{i\theta a(r)-\theta^2 b(r)/2})$ is within $\epsilon$ of $1$ in norm.
- For every real $\theta$ with $\delta(r)\le |\theta|<\pi$, the real quantity
  $\sqrt{b(r)}\,|G(re^{i\theta})|/G(r)$ is less than $\epsilon$. This bound is used only
  at radii with $b(r)>0$, which holds eventually by the capture condition.

The eventual radii in the bounds can depend on $\epsilon$ but not on $\theta$. On that tail the
quotients have nonzero denominators, since $G(r)>0$ and the complex exponential never vanishes.

Source: Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
Cambridge University Press (2009), §VIII.5.1, Definition VIII.1 (p. 565), the case $\rho=+\infty$,
and Eqs. (47)–(48) (p. 564) for the auxiliary functions. -/
def IsEntireHaymanAdmissible (G : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, AnalyticAt ℂ G z) ∧
  ∃ (R₀ : ℝ) (δ : ℝ → ℝ),
    0 < R₀ ∧
    (∀ r > R₀, 0 < (G (r : ℂ)).re ∧ (G (r : ℂ)).im = 0 ∧ 0 < δ r ∧ δ r < Real.pi) ∧
    Tendsto (haymanAuxiliaryA G) atTop atTop ∧ Tendsto (haymanAuxiliaryB G) atTop atTop ∧
    (∀ ε > 0, ∀ᶠ r in atTop, ∀ θ : ℝ, |θ| ≤ δ r →
      ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) /
        (G (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (haymanAuxiliaryA G r : ℂ) -
          ((θ ^ 2 * haymanAuxiliaryB G r / 2 : ℝ) : ℂ))) - 1‖ < ε) ∧
    (∀ ε > 0, ∀ᶠ r in atTop,
      0 < haymanAuxiliaryB G r ∧ ∀ θ : ℝ, δ r ≤ |θ| → |θ| < Real.pi →
        Real.sqrt (haymanAuxiliaryB G r) *
          ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ / (G (r : ℂ)).re < ε)

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Log wealth with idiosyncratic returns and random lifetimes

In the economy of Kasa and Lei, a unit measure of agents die at Poisson rate `δ > 0`, each one who
dies is replaced by a newborn with log wealth `x₀`, and while alive an agent's log wealth follows a
Brownian motion with drift `a₀` and volatility `b₀ > 0`. This file defines the quadratic
`Γ(s) = ½ b₀² s² - a₀ s - δ` and the stationary densities of log wealth: the probability densities
on `ℝ`, continuous, twice continuously differentiable away from `x₀` and with one-sided derivatives
at `x₀`, that solve the stationary forward equation `½ b₀² f'' - a₀ f' - δ f = 0` away from `x₀`
and whose derivative jumps by `-2δ / b₀²` at `x₀`, where newborns enter.

## Main definitions

* `gamma`: the quadratic `Γ`.
* `stationary_density`: the stationary-density predicate, given with the equivalence that
  specifies it.

## Implementation notes

The two definitions were wanted statements of this namespace. They keep their names, types and
docstrings, so the pages that link them stay linked. The positivity hypotheses of
`stationary_density` belong to its statement; the definition does not use them.

## References

* [K. Kasa and X. Lei, *Risk, uncertainty, and the dynamics of inequality* (Section 3; Section 4,
  equations (4.13)–(4.16))][kasa2017risk]
-/

@[expose] public section

namespace WantedExt.Economics.LogWealthWanted

open MeasureTheory

/-- For $\delta,a_0,b_0,s\in\mathbb R$, define
$\Gamma(s)=\tfrac12 b_0^2s^2-a_0s-\delta$.

Source: K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality" (2018),
§4, equation (4.16), p. 69. -/
noncomputable def gamma (δ a₀ b₀ s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * b₀ ^ 2 * s ^ 2 - a₀ * s - δ

/-- Let $\delta,a_0,b_0,x_0\in\mathbb R$ with $\delta>0$ and $b_0>0$.
The stationary-density predicate $P$ is specified by the following equivalence for every
$f:\mathbb R\to\mathbb R$. $P(f)$ holds if and only if $f$ is pointwise nonnegative,
Lebesgue-integrable with integral one, continuous on $\mathbb R$, and $C^2$ off $x_0$;
its finite left and right derivatives $d_-$ and $d_+$ at $x_0$ exist; and
$\tfrac12 b_0^2 f''(x)-a_0 f'(x)-\delta f(x)=0$ for every $x\ne x_0$, with
$\tfrac12 b_0^2(d_+-d_-)=-\delta$.

The one-sided derivatives are derivatives within the closed half-lines
$(-\infty,x_0]$ and $[x_0,\infty)$, respectively.

Source: K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality",
Journal of Monetary Economics 94 (2018), 60–78, typeset journal article,
§3, p. 63 (population and replacement), and §4, eqs. (4.13)–(4.16), pp. 68–69
(log-wealth dynamics, forward equation and characteristic polynomial).
The interface condition is the classical stationary restatement of the point source in
(4.14), not a separately displayed equation in the paper.
https://doi.org/10.1016/j.jmoneco.2017.11.008. -/
def stationary_density (δ a₀ b₀ x₀ : ℝ) (_hδ : 0 < δ) (_hb₀ : 0 < b₀) :
    {P : (ℝ → ℝ) → Prop // ∀ f : ℝ → ℝ, P f ↔
      (∀ x : ℝ, 0 ≤ f x) ∧
      Integrable f volume ∧
      (∫ x : ℝ, f x ∂volume) = 1 ∧
      Continuous f ∧
      ContDiffOn ℝ 2 f ({x₀}ᶜ : Set ℝ) ∧
      ∃ dLeft dRight : ℝ,
        HasDerivWithinAt f dLeft (Set.Iic x₀) x₀ ∧
        HasDerivWithinAt f dRight (Set.Ici x₀) x₀ ∧
        (∀ x : ℝ, x ≠ x₀ →
          (1 / 2 : ℝ) * b₀ ^ 2 * deriv (deriv f) x - a₀ * deriv f x - δ * f x = 0) ∧
        (1 / 2 : ℝ) * b₀ ^ 2 * (dRight - dLeft) = -δ} :=
  ⟨_, fun _ => Iff.rfl⟩

end WantedExt.Economics.LogWealthWanted

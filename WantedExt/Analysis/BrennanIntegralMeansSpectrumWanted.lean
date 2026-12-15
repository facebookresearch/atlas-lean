/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import WantedExt.Analysis.HadamardProductCircleBoundWanted

/-!
# Brennan's conjecture as the value of the integral means spectrum at minus two

This module defines the integral means spectrum $\beta_f(t)$ of a function $f$ on the unit disk and
the universal integral means spectrum $B_{\mathcal S}(t)$ of the class $\mathcal S$ of normalized
univalent functions, and states the spectrum form of Brennan's conjecture,
$B_{\mathcal S}(-2) = 1$.

## References

* [H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of
  conformal mappings* (§1, pp. 1–2)][hedenmalm2004weighted]
* [D. Bertilsson, *On Brennan's conjecture in conformal mapping*
  (§1.1, pp. 3–5)][bertilsson1999brennan]
-/

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegralMeansSpectrumWanted

open Asymptotics
open scoped Topology
open MathlibExt.Analysis.HadamardProductCircleBoundWanted (ClassS)

/-- **Integral means spectrum.** For a function $f : \mathbb{C} \to \mathbb{C}$ and a real number
$t$, consider the integral means

$$
I_f(t, r) = \frac{1}{2\pi} \int_0^{2\pi} \bigl|f'(re^{i\theta})\bigr|^t \, d\theta,
\qquad r \in \mathbb{R},
$$

the average of $|f'|^t$ over the circle of radius $|r|$ about $0$. The integral means spectrum
$\beta_f(t)$ is the infimum, in the extended real line $[-\infty, +\infty]$, of the real numbers
$\beta$ such that $I_f(t, r) = O\bigl((1 - r)^{-\beta}\bigr)$ as $r \to 1^-$: there are a
constant $C$ and a $\delta > 0$ with $|I_f(t, r)| \le C (1 - r)^{-\beta}$ for
$1 - \delta < r < 1$. It is $+\infty$ when no real $\beta$ qualifies and $-\infty$ when every
real $\beta$ does. Here $f'(z)$ is the complex derivative of $f$ at $z$ where $f$ is complex
differentiable and $0$ elsewhere, $|w|^t$ is the real power, with $0^t = 0$ for $t \neq 0$ and
$0^0 = 1$, and $I_f(t, r) = 0$ when $\theta \mapsto |f'(re^{i\theta})|^t$ is not integrable on
$[0, 2\pi]$.

Source: [H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of
conformal mappings* (§1, (1.2), p. 1)][hedenmalm2004weighted], which defines $\beta_\varphi(t)$
for $\varphi$ in the class $\mathcal S$ of normalized univalent functions, with the integral over
$-\pi \le \theta \le \pi$ and $0 < r < 1$. The extended real values and the definition for every
$f$ are added here. -/
noncomputable def integralMeansSpectrum (f : ℂ → ℂ) (t : ℝ) : EReal :=
  sInf ((fun β : ℝ => (β : EReal)) ''
    {β : ℝ | (fun r : ℝ => Real.circleAverage (fun z => ‖deriv f z‖ ^ t) 0 r) =O[𝓝[<] (1 : ℝ)]
      fun r : ℝ => (1 - r) ^ (-β)})

/-- **Universal integral means spectrum of the class S.** For a real number $t$,
$B_{\mathcal S}(t) = \sup_{f \in \mathcal S} \beta_f(t)$, the supremum in the extended real line
$[-\infty, +\infty]$ of the integral means spectra $\beta_f(t)$ (`integralMeansSpectrum`: the
infimum of the real $\beta$ with
$\frac{1}{2\pi} \int_0^{2\pi} |f'(re^{i\theta})|^t \, d\theta = O\bigl((1 - r)^{-\beta}\bigr)$
as $r \to 1^-$) over the class $\mathcal S$ (`ClassS`): the functions
$f : \mathbb{C} \to \mathbb{C}$ that are holomorphic and injective on the open unit disk
$\mathbb{D}$ with $f(0) = 0$ and $f'(0) = 1$, each taken with a sequence $(a_m)_{m \ge 0}$ of
complex numbers with $a_0 = 0$, $a_1 = 1$ and $\sum_{m \ge 0} a_m z^m = f(z)$, the series
unconditionally summable, for every $z \in \mathbb{D}$.

Source: [H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of
conformal mappings* (§1, p. 1)][hedenmalm2004weighted]. The extended real values are added
here. -/
noncomputable def universalIntegralMeansSpectrum (t : ℝ) : EReal :=
  ⨆ φ : ClassS, integralMeansSpectrum φ.f t

/-- **Brennan's conjecture as the value of the integral means spectrum at minus two.** The
proposition $B_{\mathcal S}(-2) = 1$. Here $\mathcal S$ (`ClassS`) consists of the functions
$f : \mathbb{C} \to \mathbb{C}$ that are holomorphic and injective on the open unit disk
$\mathbb{D}$ with $f(0) = 0$ and $f'(0) = 1$, each taken with a sequence $(a_m)_{m \ge 0}$ of
complex numbers with $a_0 = 0$, $a_1 = 1$ and $\sum_{m \ge 0} a_m z^m = f(z)$, the series
unconditionally summable, for every $z \in \mathbb{D}$. For $f \in \mathcal S$ and real $t$,
$I_f(t, r) = \frac{1}{2\pi} \int_0^{2\pi} |f'(re^{i\theta})|^t \, d\theta$; $\beta_f(t)$
(`integralMeansSpectrum`) is the infimum, in the extended real line $[-\infty, +\infty]$, of the
real $\beta$ with $I_f(t, r) = O\bigl((1 - r)^{-\beta}\bigr)$ as $r \to 1^-$; and
$B_{\mathcal S}(t) = \sup_{f \in \mathcal S} \beta_f(t)$ (`universalIntegralMeansSpectrum`), the
universal integral means spectrum of $\mathcal S$.

Source: [H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of
conformal mappings* (§1, pp. 1–2)][hedenmalm2004weighted], where the Brennan conjecture "may also
be expressed as $B_{\mathcal S}(-2)=1$" (p. 2); [D. Bertilsson, *On Brennan's conjecture in
conformal mapping* (§1.1, (1.15), p. 5)][bertilsson1999brennan]: "in other words $B(-2) = 1$". -/
def conjecture : Prop :=
  universalIntegralMeansSpectrum (-2) = 1

/-- **Brennan's conjecture in its spectrum form (claim).** The statement `conjecture`:
$B_{\mathcal S}(-2) = 1$, where $B_{\mathcal S}(t)$ (`universalIntegralMeansSpectrum`) is the
supremum, over the functions $f$ of the class $\mathcal S$ (`ClassS`: holomorphic and injective on
the open unit disk with $f(0) = 0$ and $f'(0) = 1$, each taken with a sequence of complex numbers
whose power series sums to $f$ on the disk), of the infimum, in the extended real line
$[-\infty, +\infty]$, of the real $\beta$ with
$\frac{1}{2\pi} \int_0^{2\pi} |f'(re^{i\theta})|^t \, d\theta = O\bigl((1 - r)^{-\beta}\bigr)$
as $r \to 1^-$.

Source: [H. Hedenmalm and S. Shimorin, *Weighted Bergman spaces and the integral means spectrum of
conformal mappings* (§1, p. 2)][hedenmalm2004weighted] and [D. Bertilsson, *On Brennan's
conjecture in conformal mapping* (§1.1, (1.15), p. 5)][bertilsson1999brennan], which state
Brennan's conjecture in this form. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.BrennanIntegralMeansSpectrumWanted

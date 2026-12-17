/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Series.RiemannRearrangement

/-!
# Real Fourier coefficients on a symmetric period

For $L > 0$ and a function $h : \mathbb{R} \to \mathbb{R}$ of period $2L$ that is integrable on
$[-L, L]$, put $q_n = n\pi/L$. This module defines the real cosine and sine coefficients
$a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt$ and
$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt$, the terms of the Fourier series
$\frac{a_0}{2} + \sum_{n \ge 1}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr)$ and its partial sums,
truncated at a common index $N$. Nothing here assumes that the series converges; the series
converges in order (`OrderedHasSum`) exactly when its partial sums converge.

## Main definitions

* `cosCoeff`, `sinCoeff`: the coefficients $a_n$ and $b_n$.
* `fourierSeriesTerm`: the terms of the Fourier series at a point.
* `fourierPartialSum`: its partial sums.

## Main results

* `orderedHasSum_fourierSeriesTerm_iff`: the Fourier series converges in order to $s$ exactly
  when its partial sums tend to $s$.

## Implementation notes

The hypotheses $L > 0$, that $h$ has period $2L$ and that $h$ is integrable on $[-L, L]$ are the
setting of the definitions; the formulas do not use them, so the coefficients take them as
arguments named with a leading underscore.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§4.2.3, pp. 200–201;
  §4.3.1, p. 208)][lebl2026diffyqs]
-/

@[expose] public section

open MeasureTheory Filter Topology
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace MathlibExt.Analysis.Fourier.RealFourierCoefficients

/-- **Cosine coefficients on a symmetric period.** Let $L > 0$, let
$h : \mathbb{R} \to \mathbb{R}$ have period $2L$ and be integrable on $[-L, L]$, and put
$q_n = n\pi/L$. For every natural number $n$, the $n$-th cosine coefficient of $h$ is

$$a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt,$$

an oriented interval integral for Lebesgue measure. The formula does not use the hypotheses on
$L$ and $h$, which are the setting in which the coefficients are defined.

Source: introduced here, for the coefficients of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs],
which are stated there without an explicit integrability hypothesis. -/
noncomputable def cosCoeff (L : ℝ) (_hL : 0 < L) (h : ℝ → ℝ)
    (_hper : Function.Periodic h (2 * L)) (_hint : IntegrableOn h (Set.Icc (-L) L)) (n : ℕ) : ℝ :=
  1 / L * ∫ t in -L..L, h t * Real.cos ((n : ℝ) * Real.pi / L * t)

/-- **Sine coefficients on a symmetric period.** Let $L > 0$, let
$h : \mathbb{R} \to \mathbb{R}$ have period $2L$ and be integrable on $[-L, L]$, and put
$q_n = n\pi/L$. For every natural number $n$, the $n$-th sine coefficient of $h$ is

$$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt,$$

an oriented interval integral for Lebesgue measure. The Fourier series uses $b_n$ for $n \ge 1$;
for $n = 0$ the formula gives $b_0 = 0$, since $\sin 0 = 0$. The formula does not use the
hypotheses on $L$ and $h$, which are the setting in which the coefficients are defined.

Source: introduced here, for the coefficients of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs],
which are stated there for $n \ge 1$ and without an explicit integrability hypothesis. -/
noncomputable def sinCoeff (L : ℝ) (_hL : 0 < L) (h : ℝ → ℝ)
    (_hper : Function.Periodic h (2 * L)) (_hint : IntegrableOn h (Set.Icc (-L) L)) (n : ℕ) : ℝ :=
  1 / L * ∫ t in -L..L, h t * Real.sin ((n : ℝ) * Real.pi / L * t)

/-- **Terms of the real Fourier series on a symmetric period.** Let $L > 0$, let
$h : \mathbb{R} \to \mathbb{R}$ have period $2L$ and be integrable on $[-L, L]$, put
$q_n = n\pi/L$, and let $a_n$ and $b_n$ be the cosine and sine coefficients of $h$,
$a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt$ and
$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt$. At a point $t \in \mathbb{R}$, the Fourier
series of $h$,

$$\frac{a_0}{2} + \sum_{n=1}^{\infty}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr),$$

has the term $c_0(t) = a_0/2$ and, for every $n \ge 1$, the term
$c_n(t) = a_n\cos(q_n t) + b_n\sin(q_n t)$. The series is the sequence of these terms; writing
it does not assume that it converges.

Source: introduced here, for the Fourier series of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs]
and, for the period $2\pi$, in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.2.3, p. 200)][lebl2026diffyqs]. -/
noncomputable def fourierSeriesTerm (L : ℝ) (hL : 0 < L) (h : ℝ → ℝ)
    (hper : Function.Periodic h (2 * L)) (hint : IntegrableOn h (Set.Icc (-L) L)) (t : ℝ)
    (n : ℕ) : ℝ :=
  if n = 0 then cosCoeff L hL h hper hint 0 / 2
  else cosCoeff L hL h hper hint n * Real.cos ((n : ℝ) * Real.pi / L * t) +
    sinCoeff L hL h hper hint n * Real.sin ((n : ℝ) * Real.pi / L * t)

/-- **Partial sums of the real Fourier series on a symmetric period.** Let $L > 0$, let
$h : \mathbb{R} \to \mathbb{R}$ have period $2L$ and be integrable on $[-L, L]$, put
$q_n = n\pi/L$, and let $a_n$ and $b_n$ be the cosine and sine coefficients of $h$,
$a_n = \frac{1}{L}\int_{-L}^{L} h(t)\cos(q_n t)\,dt$ and
$b_n = \frac{1}{L}\int_{-L}^{L} h(t)\sin(q_n t)\,dt$. For a natural number $N$ and a point
$t \in \mathbb{R}$, the $N$-th partial sum of the Fourier series of $h$ truncates its cosine and
sine terms at the common index $N$:

$$S_N(t) = \frac{a_0}{2} + \sum_{n=1}^{N}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr).$$

For $N = 0$ the sum over $n$ is empty and $S_0(t) = a_0/2$.

Source: introduced here, for the Fourier series of a $2L$-periodic function in
[J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§4.3.1, p. 208)][lebl2026diffyqs]. -/
noncomputable def fourierPartialSum (L : ℝ) (hL : 0 < L) (h : ℝ → ℝ)
    (hper : Function.Periodic h (2 * L)) (hint : IntegrableOn h (Set.Icc (-L) L)) (N : ℕ)
    (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), fourierSeriesTerm L hL h hper hint t n

/-- **Convergence in order of the real Fourier series.** Let $L > 0$, let
$h : \mathbb{R} \to \mathbb{R}$ have period $2L$ and be integrable on $[-L, L]$, put
$q_n = n\pi/L$, let $a_n$ and $b_n$ be the cosine and sine coefficients of $h$, and let $c_n(t)$
be the terms of its Fourier series at a point $t \in \mathbb{R}$: $c_0(t) = a_0/2$ and
$c_n(t) = a_n\cos(q_n t) + b_n\sin(q_n t)$ for $n \ge 1$. For every real number $s$, the series
$\sum_n c_n(t)$ converges in order to $s$, that is, $\sum_{n=0}^{N-1} c_n(t) \to s$ as
$N \to \infty$, if and only if the partial sums
$S_N(t) = \frac{a_0}{2} + \sum_{n=1}^{N}\bigl(a_n\cos(q_n t) + b_n\sin(q_n t)\bigr)$ tend to $s$
as $N \to \infty$.

Source: derived here. -/
theorem orderedHasSum_fourierSeriesTerm_iff (L : ℝ) (hL : 0 < L) (h : ℝ → ℝ)
    (hper : Function.Periodic h (2 * L)) (hint : IntegrableOn h (Set.Icc (-L) L)) (t s : ℝ) :
    OrderedHasSum (fourierSeriesTerm L hL h hper hint t) s ↔
      Tendsto (fun N => fourierPartialSum L hL h hper hint N t) atTop (𝓝 s) :=
  (tendsto_add_atTop_iff_nat (f := fun N => ∑ n ∈ Finset.range N,
    fourierSeriesTerm L hL h hper hint t n) 1).symm

end MathlibExt.Analysis.Fourier.RealFourierCoefficients

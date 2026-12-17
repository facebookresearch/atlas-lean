/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import MathlibExt.Probability.ProbabilityGeneratingFunction

@[expose] public section

open MeasureTheory

namespace MathlibExt.Combinatorics.GeneratingFunctionBoundsWanted

public theorem integral_pow_ofReal_eq_pgf (μ : Measure ℕ) (s : ℝ) :
    (∫ n : ℕ, (s : ℂ) ^ n ∂μ) = (MathlibExt.Probability.pgf id μ s : ℂ) := by
  simpa only [MathlibExt.Probability.pgf, id_eq, Complex.ofReal_pow] using
    (integral_complex_ofReal (μ := μ) (f := fun n : ℕ => s ^ n))

/-- **Generating-function bounds for discrete distribution functions.** Let $\mu,\nu$ be
probability laws on $\mathbb N$, with $F(k)=\mu(\{n:n\le k\})$ and
$G(k)=\nu(\{n:n\le k\})$. Their complex PGFs satisfy
$p(u)=\int u^n\,d\mu(n)$ and $q(u)=\int u^n\,d\nu(n)$ for $|u|\le1$;
on real arguments these agree with `MathlibExt.Probability.pgf`. Set
$d=\sup_{k\in\mathbb N}|F(k)-G(k)|$.

If both laws have finite first moments, then for every $0<T<\pi$,
$$d\le\frac14\int_{[-T,T]\setminus\{0\}}
\frac{|p(e^{it})-q(e^{it})|}{|t|}\,dt
+\frac{\pi}{2T}\sup_{T\le|t|\le\pi}|p(e^{it})-q(e^{it})|.$$
Independently, if $p,q$ extend holomorphically to $|u|<R$ with $R>1$, then every $1<r<R$
satisfies $d\le\sup_{|u|=r}|p(u)-q(u)|/(r-1)$. The integral uses Lebesgue measure.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge
University Press, 2009, §IX.2.2, Theorem IX.2(i)–(ii), Eqs. (11)–(13), p. 625,
[book](https://ac.cs.princeton.edu/home/AC.pdf) and
[errata](https://ac.cs.princeton.edu/errata). The outer-arc factor $\pi/(2T)$ follows from
the proof and corrects the factor printed in Eq. (11). -/
public theorem_wanted generating_function_bounds
    (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q : ℂ → ℂ)
    (hp : ∀ u : ℂ, ‖u‖ ≤ 1 → p u = ∫ n : ℕ, u ^ n ∂μ)
    (hq : ∀ u : ℂ, ‖u‖ ≤ 1 → q u = ∫ n : ℕ, u ^ n ∂ν) :
    let F : ℕ → ℝ := fun k => μ.real {n : ℕ | n ≤ k}
    let G : ℕ → ℝ := fun k => ν.real {n : ℕ | n ≤ k}
    let d : ℝ := sSup (Set.range fun k : ℕ => |F k - G k|)
    let Δ : ℝ → ℝ := fun t =>
      ‖p (Complex.exp ((t : ℂ) * Complex.I)) -
        q (Complex.exp ((t : ℂ) * Complex.I))‖
    (∀ (hμ : Integrable (fun n : ℕ => (n : ℝ)) μ)
        (hν : Integrable (fun n : ℕ => (n : ℝ)) ν)
        (T : ℝ) (hT : 0 < T) (hTπ : T < Real.pi),
      d ≤ (1 / 4 : ℝ) * (∫ t in Set.Icc (-T) T \ {0}, Δ t / |t|) +
        (Real.pi / (2 * T)) *
          sSup (Δ '' {t : ℝ | T ≤ |t| ∧ |t| ≤ Real.pi})) ∧
    (∀ (R : ℝ) (hR : 1 < R)
        (hpR : DifferentiableOn ℂ p (Metric.ball 0 R))
        (hqR : DifferentiableOn ℂ q (Metric.ball 0 R))
        (r : ℝ) (hr : 1 < r) (hrR : r < R),
      d ≤ sSup ((fun u : ℂ => ‖p u - q u‖) '' {u : ℂ | ‖u‖ = r}) / (r - 1))

end MathlibExt.Combinatorics.GeneratingFunctionBoundsWanted

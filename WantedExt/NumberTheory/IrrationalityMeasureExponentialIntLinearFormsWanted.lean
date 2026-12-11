/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import MathlibExt.NumberTheory.DiophantineApproximation.IrrationalityExponent

@[expose] public section

namespace MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted

/-- **Irrationality measure from exponential integer linear forms.** Let $\alpha \in \mathbb{R}$,
and suppose $(p_n)_{n \in \mathbb{N}}$ and $(q_n)_{n \in \mathbb{N}}$ are sequences of integers
with $q_n \alpha - p_n \ne 0$ for all sufficiently large $n$. If there exist positive real numbers
$\sigma > 0$ and $\tau > 0$ such that
$$\limsup_{n \to \infty} \frac{\log |q_n|}{n} \le \sigma
\qquad\text{and}\qquad
\lim_{n \to \infty} \frac{\log |q_n \alpha - p_n|}{n} = -\tau,$$
where $\log$ is the natural logarithm and $\log 0 = -\infty$ is understood in the upper limit,
then $\alpha$ is irrational and its irrationality exponent $\mu(\alpha)$ satisfies
$$\mu(\alpha) \le 1 + \frac{\sigma}{\tau}.$$

The sequences are indexed by $\mathbb{N}$; the finitely many additional indices do not affect
the limits. The upper limit is taken in the extended reals, with value $-\infty$ at indices
where $q_n = 0$.

Source: M. Hata, *Rational approximations to $\pi$ and some other numbers*, Acta Arithmetica
63 (1993), no. 4, pp. 335–349, Remark 2.1, a related form for irrational $\alpha$ with
$\lim_{n \to \infty} \frac{\log |q_n|}{n} = \sigma$ and
$\limsup_{n \to \infty} \frac{\log |q_n \alpha - p_n|}{n} \le -\tau$,
https://doi.org/10.4064/aa-63-4-335-349.
Source: G. Rhin and C. Viola, *On a permutation group related to $\zeta(2)$*, Acta
Arithmetica 77 (1996), no. 1, pp. 23–56, Lemma 2.1,
https://doi.org/10.4064/aa-77-1-23-56.
Source: J. M. Borwein and P. B. Borwein, *Pi and the AGM: A Study in Analytic Number Theory
and Computational Complexity*, Wiley-Interscience, 1987, §11.3, Lemma 11.1. -/
public theorem_wanted irrationalityMeasure_exponential_int_linear_forms
    (α : ℝ) (p q : ℕ → ℤ) (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hne : ∀ᶠ n in Filter.atTop, (q n : ℝ) * α - (p n : ℝ) ≠ 0)
    (hD : Filter.limsup (fun n : ℕ => if q n = 0 then (⊥ : EReal)
      else (((Real.log |(q n : ℝ)| / (n : ℝ) : ℝ) : EReal))) Filter.atTop ≤ (σ : EReal))
    (hE : Filter.Tendsto (fun n : ℕ => Real.log |(q n : ℝ) * α - (p n : ℝ)| / (n : ℝ))
      Filter.atTop (nhds (-τ))) :
    Irrational α ∧ Real.irrationalityExponent α ≤ ENNReal.ofReal (1 + σ / τ)

end MathlibExt.NumberTheory.IrrationalityMeasureExponentialIntLinearFormsWanted

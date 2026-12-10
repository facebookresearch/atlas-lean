/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# The variance of a weighted sum of pairwise independent random variables

For pairwise independent real random variables `ε i` in `L²`, indexed by a finite type, and real
weights `a i`, the variance of `∑ i, a i * ε i` is `∑ i, a i ^ 2 * Var(ε i)`.

## Main results

* `ProbabilityTheory.variance_sum_const_mul_of_pairwise_indepFun`: the variance of a weighted sum
  of pairwise independent random variables in `L²`.

## References

* D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
  aggregate fluctuations", Econometrica 80 (2012), 1977–2016.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Variance of a weighted sum of independent shocks.** Let $\mu$ be a probability measure, let
$\iota$ be a finite index set, let $\varepsilon_i$, $i \in \iota$, be pairwise independent real
random variables in $L^2(\mu)$, and let $a_i \in \mathbb{R}$ for $i \in \iota$. Then
$$
\operatorname{Var}\Bigl(\sum_{i \in \iota} a_i \varepsilon_i\Bigr)
  = \sum_{i \in \iota} a_i^2 \operatorname{Var}(\varepsilon_i).
$$
That $\mu$ is a probability measure is the source's hypothesis, which the identity does not need:
it holds for a single index, or when every $\varepsilon_i$ vanishes almost everywhere, and
otherwise a function in $L^2(\mu)$ that is not almost everywhere zero and is independent of
another one already makes $\mu$ a probability measure.

Source's version: the source states
$(\operatorname{var} y_n)^{1/2} = \bigl(\sum_i \sigma_{in}^2 v_{in}^2\bigr)^{1/2}$ for aggregate
output $y_n = \sum_i v_{in} \varepsilon_{in}$, whose weights $v_{in}$ are the entries of the
influence vector, and for sectoral shocks $\varepsilon_{in}$ of mean zero (Assumption 2(a)) and
variances $\sigma_{in}^2$ (Assumption 2(b)) that are independent across sectors. The identity for
arbitrary real weights, for random variables of arbitrary means and under pairwise independence
is derived here.

Source: D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of
aggregate fluctuations", Econometrica 80 (2012), 1977–2016 (read in the published article as posted
by Columbia Business School), Section 3.1, the formula for aggregate volatility before equation (6)
(p. 1988), with Assumption 2 (p. 1987) and the independence of the shocks (Section 2, p. 1984). -/
theorem variance_sum_const_mul_of_pairwise_indepFun {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [_hμ : IsProbabilityMeasure μ] [Fintype ι] {ε : ι → Ω → ℝ}
    (hε : ∀ i, MemLp (ε i) 2 μ) (hindep : Pairwise fun i j => ε i ⟂ᵢ[μ] ε j) (a : ι → ℝ) :
    Var[fun ω => ∑ i, a i * ε i ω; μ] = ∑ i, a i ^ 2 * Var[ε i; μ] := by
  have hsum : (fun ω => ∑ i, a i * ε i ω) = ∑ i, fun ω => a i * ε i ω := by
    funext ω
    simp [Finset.sum_apply]
  rw [hsum, IndepFun.variance_sum (fun i _ => (hε i).const_mul (a i))
    (fun i _ j _ hij => (hindep hij).comp (measurable_const_mul (a i))
      (measurable_const_mul (a j)))]
  exact Finset.sum_congr rfl fun i _ => variance_const_mul (a i) (ε i) μ

end ProbabilityTheory

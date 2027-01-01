# The interval test for generalized Laguerre multipliers

Take $\alpha>-1$ real and an arbitrary sequence $(a_k)_{k\ge0}$ of real numbers. Define

$$
\lambda_n=\sum_{k=0}^n\binom nk a_k,\qquad
p(y)=\sum_{k\ge0}\binom{k+\alpha}{k}a_k y^k\in\mathbb R[[y]].
$$

Suppose there is no integer $j\ge0$ such that $\lambda_n=0$ for all $n\notin\{j,j+1\}$. Let $T$ be the real-linear operator on $\mathbb R[x]$ determined for $n\ge0$ by

$$
T(L_n^{(\alpha)})=\lambda_n L_n^{(\alpha)},\qquad
L_n^{(\alpha)}(x)=\sum_{j=0}^n\binom{n+\alpha}{n-j}\frac{(-x)^j}{j!}.
$$

Use $\binom um=\prod_{i=0}^{m-1}(u-i)/m!$ for $u$ real and $m$ a nonnegative integer, with empty product one.

Then $T$ preserves real-rootedness **if and only if** $p$ has only finitely many nonzero coefficients and every complex zero of the resulting polynomial belongs to $[-1,0]$. There is no initial convergence hypothesis. Preservation allows a zero output on any input having only real zeros, and constants are included.

## Depends on

- [The weighted series and the binomial transform](weighted-series-and-binomial-transform.md)
- [Nontrivial support for Laguerre multipliers](nontrivial-laguerre-support.md)
- [Diagonal action in the generalized Laguerre basis](laguerre-diagonal-operator.md)
- [Preservation of real zeros by a linear operator](preserving-real-zeros.md)
- [Real-rooted polynomials](../is-real-rooted.md)
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)
- [Generalized binomial coefficient of complex arguments](../../../../Combinatorics/binomial-coefficients/binomial-sums/knuth-s-old-sum/gamma-binom.md)

## Proof depends on

- [No internal gap in the support of a Laguerre preserver](support-of-laguerre-preservers.md), to exclude rank at most two for a nontrivial preserver.
- [The symbol test for preservation of real zeros](symbol-test-for-real-zero-preservers.md)
- [Exclusion of the reflected Laguerre symbol](exclusion-of-the-reflected-symbol.md)
- [Confinement of the zeros of the weighted series](zeros-of-the-weighted-series.md)
- [Polynomiality of the weighted series](elimination-of-the-exponential-factor.md)
- [From interval zeros to the unreflected symbol](symbol-from-interval-zeros.md)

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), Problem 1 and (1.1), p. 1; support convention, pp. 1–2; Theorem 1.1 and Remark 1.3, p. 2; proof in §2, pp. 2–7. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
- Mathlib, [`PowerSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L56-L57) and [`MvPowerSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean#L85-L86) for formal series, with [`PowerSeries.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L111), [`PowerSeries.coeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L76-L77) and [`PowerSeries.coeff_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L113-L115) for their coefficient convention.

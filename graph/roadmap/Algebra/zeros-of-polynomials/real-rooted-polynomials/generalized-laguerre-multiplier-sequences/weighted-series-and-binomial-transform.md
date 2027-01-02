# The weighted series and the binomial transform

For $\alpha>-1$ real and a sequence $a=(a_k)_{k\ge0}$ of real numbers, form the pair consisting of the sequence $\lambda$ and the formal series $p\in\mathbb R[[y]]$ given by

$$
\lambda_n=\sum_{k=0}^n\binom nk a_k\quad(n\ge0),\qquad
p(y)=\sum_{k\ge0}\binom{k+\alpha}{k}a_k y^k.
$$

The weight of $a_k$ in the series is $\prod_{j=1}^k(\alpha+j)/k!$, including weight one at $k=0$. No convergence is assumed.

## Depends on

- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md)
- [Generalized binomial coefficient of complex arguments](../../../../Combinatorics/binomial-coefficients/binomial-sums/knuth-s-old-sum/gamma-binom.md), with lower argument $k$ and upper argument $k+\alpha$.

## Related results

- [Binomial inversion](../../../../Combinatorics/stirling-bell-eulerian/bernoulli-euler-genocchi/carlitz-q-bernoulli-polynomials/binomial-inversion-iff.md), for recovering the input sequence from $\lambda$.

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), Theorem 1.1 and Remark 1.3, p. 2. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
- Mathlib, [`PowerSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L56-L57) and [`MvPowerSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean#L85-L86) for formal series, with [`PowerSeries.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L111), [`PowerSeries.coeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L76-L77) and [`PowerSeries.coeff_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L113-L115) for their coefficient convention.

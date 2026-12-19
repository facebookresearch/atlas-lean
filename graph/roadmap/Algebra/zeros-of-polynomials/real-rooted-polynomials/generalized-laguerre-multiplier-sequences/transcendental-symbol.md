# The transcendental symbol of a polynomial operator

For a real-linear map $T:\mathbb R[x]\to\mathbb R[x]$, its symbol in the negative exponential convention is the series

$$
G_T(x,y)=\sum_{n\ge0}\frac{(-1)^n}{n!}\,T(x^n)y^n\in\mathbb R[x][[y]].
$$

Here $x$ is the polynomial variable and $y$ is an independent formal variable.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Linear map](../../../modules/linear-map.md)

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), §2, definition before Theorem 2.1, p. 3. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
- Julius Borcea and Petter Brändén, [*Pólya–Schur master theorems for circular domains and their boundaries*](https://arxiv.org/pdf/math/0607416v6), arXiv:math/0607416v6 (27 July 2008), Notation 3 and Remark 1, p. 6, for the modified symbol. The [arXiv listing](https://arxiv.org/abs/math/0607416v6) (read 19 December 2026) identifies this as the final version accepted for *Annals of Mathematics* and gives the journal reference. Journal edition: [*Annals of Mathematics* **170** (2009), no. 1, 465–492](https://doi.org/10.4007/annals.2009.170.465) (not read; unverified).
- Mathlib, [`PowerSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L56-L57) and [`MvPowerSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Basic.lean#L85-L86) for formal series, with [`PowerSeries.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L111), [`PowerSeries.coeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L76-L77) and [`PowerSeries.coeff_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Basic.lean#L113-L115) for their coefficient convention.

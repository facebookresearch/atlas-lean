# The Laguerre symbol in terms of formal derivatives

For real $\alpha>-1$ and real $(a_k)_{k\ge0}$, take their binomial transform $\lambda$ and weighted series $p$. Write $T=T_{\alpha,\lambda}$ for the Laguerre diagonal map. Then in $\mathbb R[x][[y]]$,

$$
G_T(x,y)=e^{-xy}\sum_{k\ge0}\frac{p^{(k)}(y)\,(-xy(1+y))^k}{k!\prod_{j=1}^k(\alpha+j)}.
$$

Here $p^{(k)}$ denotes $k$ formal derivatives in $y$, $p^{(0)}=p$, an empty product is one and the exponential is formal.

## Depends on

- [The weighted series and the binomial transform](weighted-series-and-binomial-transform.md)
- [Diagonal action in the generalized Laguerre basis](laguerre-diagonal-operator.md)
- [The transcendental symbol of a polynomial operator](transcendental-symbol.md)

## Proof depends on

- [The symbol as a series of shifted Laguerre polynomials](laguerre-expansion-of-the-symbol.md)
- [Binomial inversion](../../../../Combinatorics/stirling-bell-eulerian/bernoulli-euler-genocchi/carlitz-q-bernoulli-polynomials/binomial-inversion-iff.md)
- [Generalized binomial coefficient of complex arguments](../../../../Combinatorics/binomial-coefficients/binomial-sums/knuth-s-old-sum/gamma-binom.md)

## Sources

- Petter Brändén and Elin Ottergren, [*A characterization of multiplier sequences for generalized Laguerre bases*](https://arxiv.org/pdf/1210.7151v2), arXiv:1210.7151v2 (20 April 2013), Equation (2.2), the coefficient identity following it and Corollary 2.3, p. 4. The [arXiv listing](https://arxiv.org/abs/1210.7151v2) (read 19 December 2026) identifies this revision as accepted for *Constructive Approximation*. Journal edition: [*Constructive Approximation* **39** (2014), no. 3, 585–596](https://doi.org/10.1007/s00365-013-9204-4) (not read; unverified).
- Mathlib, [`PowerSeries.derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Derivative.lean#L50-L51), [`PowerSeries.coeff_derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Derivative.lean#L60-L62) and [`PowerSeries.coeff_iterate_derivative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Derivative.lean#L66-L73) with [`Nat.ascFactorial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Factorial/Basic.lean#L200-L202) for iterated formal differentiation.

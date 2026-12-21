# Moving the coefficient test to the unit disk

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Set $H(X)=F(m+rX)$ and let $U=\{z\in\mathbb C:|z|<1\}$. For an integer $0\le k\le n$ and real $K\ge1$, the test $T_k(\Delta,K,F)$ holds if and only if $T_k(U,K,H)$ holds. In the test on $U$, one compares the absolute value of the coefficient of $X^k$ in $H$ with $K$ times the sum of the absolute values of its other coefficients. The substitution is made before testing.

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)
- [Composition of regular functions](../../../polynomials/polynomial-maps-between-affine-spaces/comp.md)
- [Substitution of one univariate polynomial into another](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)

## Proof depends on

- [Taylor expansion of an entire function](../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/has-sum-wiman-taylor-coefficient-mul-pow.md)
- [Composition of regular functions](../../../polynomials/polynomial-maps-between-affine-spaces/comp.md)
- [The polynomial shift is the Taylor shift](../../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift-eq-taylor.md)
- [Taylor coefficients as values of Hasse derivatives](taylor-coefficients.md)
- [Comparing repeated ordinary differentiation with a Hasse derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md)
- [Evaluation of a composite polynomial proceeds from the inside out](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/evaluation-of-a-composite-polynomial-proceeds-fr/statement.md)
- [Coefficients after scaling the polynomial variable](scaled-variable-coefficients.md)
- [Natural degree is multiplicative under polynomial composition](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/degree.md)

## Related results

- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), §2 for the translated and rescaled polynomial, and §3.1, Definition 1 and (3), p. 12, for the unit-disk form of the comparison; equation (1), p. 4.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)

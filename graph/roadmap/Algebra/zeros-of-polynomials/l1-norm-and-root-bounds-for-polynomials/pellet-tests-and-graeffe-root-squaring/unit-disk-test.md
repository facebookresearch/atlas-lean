# Moving the coefficient test to the unit disk

Let $F\in\mathbb C[X]$ have degree $n\ge2$ and leading coefficient $a_n$ with $1/4<|a_n|\le1$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, with $m\in\mathbb C$ and $r>0$. Set $H(X)=F(m+rX)$ and let $U=\{z\in\mathbb C:|z|<1\}$. For an integer $0\le k\le n$ and real $K\ge1$, the test $T_k(\Delta,K,F)$ holds if and only if $T_k(U,K,H)$ holds. In the test on $U$, one compares the absolute value of the coefficient of $X^k$ in $H$ with $K$ times the sum of the absolute values of its other coefficients. The substitution is made before testing.

## Depends on

- [The strict coefficient test on a disk](coefficient-test.md)
- [Composition of regular functions](../../../polynomials/polynomial-maps-between-affine-spaces/comp.md)

## Proof depends on

- [Taylor expansion of an entire function](../../../../Analysis/complex-analysis/entire-functions/wiman-valiron-theory/has-sum-wiman-taylor-coefficient-mul-pow.md)
- [Composition of regular functions](../../../polynomials/polynomial-maps-between-affine-spaces/comp.md)

## Expansion

The required coefficient identity is the finite Taylor expansion of the translated polynomial after scaling its variable.

## Related results

- [Root bound by the L1 norm](../aeval-lt-l1-norm-of-monic-of-aeval-eq-ze.md)

## Sources

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v4), arXiv:1509.06231v4 (8 November 2016), §2 for the translated and rescaled polynomial, and §3.1, Definition 1 and (3), p. 12, for the unit-disk form of the comparison; equation (1), p. 4.
- R. Becker, M. Sagraloff, V. Sharma and C. Yap, *A near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*, Journal of Symbolic Computation 86 (2018), 51–96 (not read; unverified)

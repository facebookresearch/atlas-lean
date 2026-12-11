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

- R. Becker, M. Sagraloff, V. Sharma and C. Yap, [*A simple near-optimal subdivision algorithm for complex root isolation based on the Pellet test and Newton iteration*](https://arxiv.org/pdf/1509.06231v3), arXiv:1509.06231v3 (published version: J. Symbolic Comput. 86, 51–96); §2, p. 10, for the change of variable; §3.1, paragraph after Definition 1, p. 11, for the equivalence. Equation (1), p. 4, gives the input normalization.

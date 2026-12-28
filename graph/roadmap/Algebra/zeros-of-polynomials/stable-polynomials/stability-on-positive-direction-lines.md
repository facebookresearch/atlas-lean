# Testing stability on lines of strictly positive direction

Let $n\ge 1$ and $p\in\mathbb C[z_1,\ldots,z_n]$. The polynomial $p$ is stable, meaning nonzero whenever all coordinates have positive imaginary part, if and only if for every $a\in\mathbb R^n$ and every $v\in\mathbb R^n$ with $v_j>0$ for all $j$, the polynomial

$$
t\longmapsto p(a_1+v_1t,\ldots,a_n+v_nt)
$$

has no zero in the open upper half-plane. An identically zero restriction does not pass the test.

## Depends on

- [Stable polynomials](is-stable.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- Real and imaginary parts of a complex number, and evaluation of a polynomial after affine substitution.

## Sources

- Julius Borcea and Petter Brändén, [*Multivariate Pólya-Schur classification problems in the Weyl algebra*](https://arxiv.org/pdf/math/0606360v6), arXiv:math/0606360v6 (2009), §2, Lemma 2.1, p. 8. The [record](https://arxiv.org/abs/math/0606360) names *Proc. Lond. Math. Soc.*

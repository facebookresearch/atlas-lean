# Composing two Hasse derivatives

For a unital semiring $R$, let $D_j$ be the order-$j$ Hasse derivative on $R[X]$. For nonnegative integers $k$ and $\ell$, the following is an equality of $R$-linear operators:

$$
D_k\circ D_\ell=\binom{k+\ell}{k}D_{k+\ell}.
$$

The scalar on the right acts by repeated addition. Either index may be zero.

## Sources

- Felix Fontein, [*The Hasse derivative*](https://math.fontein.de/2009/08/12/the-hasse-derivative/), 12 August 2009, Theorem, assertion 3, for polynomials over a ring, with the symmetric choice of lower binomial index. The displayed operator equality allows a unital semiring. (not read; unverified)
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.hasseDeriv_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L155 "Polynomial.hasseDeriv_comp").

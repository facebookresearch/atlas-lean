# Comparing repeated ordinary differentiation with a Hasse derivative

Let $R$ be a unital semiring, let $k\geq0$ be an integer, and write $\partial$ for the ordinary formal derivative on $R[X]$. As functions on $R[X]$ one has

$$
\partial^{\circ k}=k!\,D_k.
$$

On the left the operator is applied $k$ times, with the identity as its zeroth iterate. On the right $k!$ acts additively on the output of the order-$k$ Hasse derivative. The equality does not require $k!$ to be a unit.

## Sources

- Felix Fontein, [*The Hasse derivative*](https://math.fontein.de/2009/08/12/the-hasse-derivative/), 12 August 2009, Theorem, assertion 2, for polynomials over a ring. The semiring statement is the identity after multiplication by the factorial, not a formula that divides by it. (not read; unverified)
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.factorial_smul_hasseDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L134 "Polynomial.factorial_smul_hasseDeriv").

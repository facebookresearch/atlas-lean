# Supersingularity of the curves with j-invariant 0 and 1728

Let $p$ be an odd prime and let $E$ be an elliptic curve over an algebraic closure $\overline{\mathbb F}_p$ of $\mathbb F_p$.

1. If $j(E) = 1728$, then $E$ is [supersingular](is-supersingular.md) if and only if $p \equiv 3 \pmod 4$.
2. If $j(E) = 0$ and $p \ge 5$, then $E$ is supersingular if and only if $p \equiv 2 \pmod 3$.

For $p = 3$ the values $0$ and $1728$ coincide, and item 1 says that the curves with $j(E) = 0$ are supersingular. For $p = 2$ the values coincide too, and the [supersingular curves are those with $j(E) = 0$](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-polynomials-and-the-j-function/supersingular-jset/ss-jset-two.md).

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)

## Proof depends on

- [The odd-characteristic Hasse coefficient criterion](../hasse-invariant-and-the-legendre-curve/odd-characteristic-hasse-coefficient-criterion.md), applied to $y^2 = x^3 + x$ and to $y^2 = x^3 + 1$
- Over a separably closed field, elliptic Weierstrass models with equal j-invariant differ by a change of variables (Mathlib, `WeierstrassCurve.exists_variableChange_of_j_eq`)

## Expansion

A good expansion computes the two Hasse coefficients, each of which is $0$ or a binomial coefficient that $p$ does not divide.

## Sources

- ATLAS, [The odd-characteristic Hasse coefficient criterion](../hasse-invariant-and-the-legendre-curve/odd-characteristic-hasse-coefficient-criterion.md), for the criterion only. The main result is derived here.
- Mathlib, [`WeierstrassCurve.exists_variableChange_of_j_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/IsomOfJ.lean#L329 "WeierstrassCurve.exists_variableChange_of_j_eq"), for the isomorphism of curves with the same $j$-invariant.

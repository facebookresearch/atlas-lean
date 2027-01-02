# Legendre parameters with a given j-invariant

Let $k$ be an algebraically closed field of characteristic different from $2$. For $t \in k \setminus \{0, 1\}$ the [Legendre curve](legendre-curve.md) $W_t \colon y^2 = x (x - 1)(x - t)$ is an elliptic curve with, by the [Legendre form of the j-invariant](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/legendre-j.md),

$$
j(W_t) = \frac{256\, (t^2 - t + 1)^3}{t^2 (t - 1)^2} ,
$$

and every elliptic curve over $k$ is isomorphic to some $W_t$. For $j \in k$ let $n(j)$ be the number of the $t \in k \setminus \{0, 1\}$ with $j(W_t) = j$.

1. If the characteristic of $k$ is not $3$, then $n(0) = 2$, $n(1728) = 3$, and $n(j) = 6$ for all other $j$.
2. If the characteristic of $k$ is $3$, then $n(0) = 1$, and $n(j) = 6$ for all other $j$.

The parameters with the same $j$-invariant as $t$ are

$$
t, \quad 1 - t, \quad \frac1t, \quad \frac{1}{1 - t}, \quad \frac{t}{t - 1}, \quad \frac{t - 1}{t} .
$$

## Depends on

- [Legendre curve](legendre-curve.md)
- [Legendre form of the j-invariant](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/legendre-j.md)

## Proof depends on

- [The Legendre j-invariant is invariant under inversion](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-functions/legendre-j-inv.md)
- [Variable change towards Legendre form](../../weierstrass-equations-and-coordinates/legendre-modulus-of-a-weierstrass-curve/legendre-variable-change.md), for the change of variables that moves two of the roots to $0$ and $1$

## Expansion

The parameters with the invariant $j$ are the roots of the polynomial $256(X^2-X+1)^3-jX^2(X-1)^2$ of degree six, and for $j=j(W_t)$ its roots are the six expressions above, with multiplicity. A good expansion determines the orbits of the group of these six substitutions, whose nontrivial elements have the fixed points $-1$, $2$, $\frac12$ and the roots of $t^2 - t + 1$.

## Sources

- ATLAS, [Legendre curve](legendre-curve.md), for the definition only. The main result is derived here.

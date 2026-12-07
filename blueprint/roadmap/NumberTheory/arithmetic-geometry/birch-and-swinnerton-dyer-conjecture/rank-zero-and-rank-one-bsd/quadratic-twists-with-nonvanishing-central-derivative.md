# Quadratic twists of an elliptic curve with nonvanishing central derivative

For every elliptic curve $E$ over $\mathbb{Q}$ of conductor $N$ with global root number $w(E) = +1$, there exist infinitely many imaginary quadratic fields $K$ satisfying the Heegner hypothesis for $N$ such that $L'(E, \varepsilon_K, 1) \ne 0$.

Let $E$ be an elliptic curve over $\mathbb{Q}$ of conductor $N$ whose global root number satisfies $w(E) = +1$. Then there exist infinitely many negative fundamental discriminants $D_K \ne -3, -4$ coprime to $N$ such that:

1. every prime factor $\ell \mid N$ splits in $K = \mathbb{Q}(\sqrt{D_K})$ (equivalently, $\varepsilon_K(\ell) = 1$ for every $\ell \mid N$, where $\varepsilon_K$ is the quadratic Dirichlet character of $D_K$);
2. the twisted $L$-function $L(E, \varepsilon_K, s)$ has a simple zero at $s = 1$:

$$
L(E, \varepsilon_K, 1) = 0 \qquad \text{and} \qquad L'(E, \varepsilon_K, 1) \ne 0.
$$

## Expansion

Decompose the proof following Bump–Friedberg–Hoffstein (1990) and Murty–Murty (1991):

- functional equation of the quadratic twist $L(E, \varepsilon_K, s)$ showing that when $w(E) = +1$ and every prime dividing $N$ splits in $K = \mathbb{Q}(\sqrt{D_K})$ with $D_K < 0$, the twisted root number is $w(E \otimes \varepsilon_K) = \varepsilon_K(-N) w(E) = -1$, forcing $L(E, \varepsilon_K, 1) = 0$;
- either the Bump–Friedberg–Hoffstein method computing the analytic behavior of a Dirichlet series of first derivatives $\sum_D L'(f, \chi_D, 1) |D|^{-w}$ via Eisenstein series on the metaplectic double cover of $\mathrm{GL}_2$ (Bump–Friedberg–Hoffstein 1990, Theorem, p. 544);
- or the Murty–Murty analytic first-moment asymptotic for $\sum_{D} L'(f, \chi_D, 1)$ over fundamental discriminants $D < 0$ in congruence classes modulo $4N$ (Murty–Murty 1991, Theorem, p. 448).

## Depends on

- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the global root number $w(E)$ and entire continuation of $L(E, s)$
- [Quadratic Dirichlet character of a fundamental discriminant](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md), for the quadratic Dirichlet character $\varepsilon_K$
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md), for negative fundamental discriminants $D_K$

## Proof depends on

- [Modularity of elliptic curves over $\mathbb{Q}$](../../../../AlgebraicGeometry/elliptic-curves/modularity-of-elliptic-curves-over-q.md), identifying $L(E, s)$ with the $L$-function of a weight-$2$ newform of level $N$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the twisted functional equation forcing $L(E, \varepsilon_K, 1) = 0$

## Sources

- Daniel Bump, Solomon Friedberg, and Jeffrey Hoffstein, [*Nonvanishing theorems for $L$-functions of modular forms and their derivatives*](https://doi.org/10.1007/BF01233440), Invent. Math. 102 (1990), 543–618, Theorem, p. 544.
- M. Ram Murty and V. Kumar Murty, [*Mean values of derivatives of modular $L$-series*](https://doi.org/10.2307/2944316), Ann. of Math. 133 (1991), 447–475, Theorem, p. 448.

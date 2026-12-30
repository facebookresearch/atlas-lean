# Strebel's theorem on quadratic differentials with given perimeters

Let $C$ be a compact Riemann surface of [genus](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md) $g$, let $p_1, \dots, p_n$ be distinct points of $C$ with $n \ge 1$ and $2g - 2 + n > 0$, and let $L_1, \dots, L_n$ be positive real numbers.

A meromorphic quadratic differential $q$ on $C$ is a meromorphic section of the square of the holomorphic cotangent bundle; in a local coordinate $z$ it is $q = f(z)\, dz^2$ with $f$ meromorphic. A **horizontal trajectory** of $q$ is a maximal smooth curve in $C$, without the zeros and poles of $q$, on whose nonzero tangent vectors $q$ is real and positive. A trajectory is **closed** if it is a simple closed curve, and **critical** if it tends to a zero of $q$ in at least one of its two directions. The length of a curve is the integral of $|q|^{1/2}$ along it.

Then there is exactly one meromorphic quadratic differential $q$ on $C$ with the following properties:

1. $q$ is holomorphic on $C \setminus \{p_1, \dots, p_n\}$, and in a local coordinate $z$ with $z(p_i) = 0$

    $$q = -\Bigl(\frac{L_i}{2 \pi}\Bigr)^2 \frac{dz^2}{z^2}\,\bigl(1 + O(z)\bigr) \qquad (i = 1, \dots, n);$$

2. the union $K$ of the zeros and the critical horizontal trajectories of $q$ is compact, and $C \setminus K$ is the disjoint union of $n$ open sets $D_1, \dots, D_n$, each homeomorphic to a disc, with $p_i \in D_i$, such that $D_i \setminus \{p_i\}$ is a union of closed horizontal trajectories of length $L_i$.

It is called the **Strebel differential** (or Jenkins–Strebel differential) of $(C; p_1, \dots, p_n; L_1, \dots, L_n)$.

## Depends on

- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)

## Proof depends on

- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)

## Expansion

First compare the statement with the cited theorem, in particular the normalization of the leading coefficient at $p_i$ and the description of the complement of $K$. A good expansion has pages for the local form of a quadratic differential at a zero and at a pole of order $2$, for the horizontal trajectories and the annuli that closed trajectories sweep out, for the existence of $q$ by an extremal problem for the moduli of these annuli, and for its uniqueness by comparing lengths and areas.

## Sources

- K. Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete 5, Springer, 1984, Chapter VI, Theorem 23.2, for $n = 1$, and Theorem 23.5, pp. 135–146, for $n \ge 2$, [https://doi.org/10.1007/978-3-662-02414-0](https://doi.org/10.1007/978-3-662-02414-0).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), Theorem 2.1 and the remark after it, p. 5, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526), which assigns the case $n = 1$ to Strebel's Theorem 23.2 and the case $n \ge 2$ to his Theorem 23.5.
- M. Mulase and M. Penkava, *Ribbon graphs, quadratic differentials on Riemann surfaces, and algebraic curves defined over $\overline{\mathbb{Q}}$*, Asian J. Math. 2 (1998), 875–920, Theorem 4.2, pp. 899–900, [https://doi.org/10.4310/AJM.1998.v2.n4.a11](https://doi.org/10.4310/AJM.1998.v2.n4.a11).

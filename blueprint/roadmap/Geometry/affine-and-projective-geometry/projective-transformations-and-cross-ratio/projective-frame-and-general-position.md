# Projective frame and general position

A projective frame of an $n$-dimensional projective space $\mathbb{P}(V)$ over a field $K$ is an ordered tuple of $n + 2$ points in general position through dimension $n$.

Let $K$ be a field and $V$ a $K$-vector space of finite dimension $n + 1 \ge 2$. An ordered $(n + 2)$-tuple of points $(P_0, P_1, \dots, P_n, P_{n+1})$ in $\mathbb{P}(V)$ is a **projective frame** of $\mathbb{P}(V)$ if it is in [general position through dimension $n$](../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/is-general-position-3.md): every $n + 1$ of its points are projectively independent.

Equivalently, there exists a basis $(e_0, e_1, \dots, e_n)$ of $V$, unique up to simultaneous multiplication by a single nonzero scalar $\lambda \in K^\times$, such that $P_i = K e_i$ for $0 \le i \le n$ and $P_{n+1} = K(e_0 + e_1 + \dots + e_n)$.

## Depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)
- [General position of projective points](../../discrete-geometry/part-01/convex-and-general-position-of-point-sets/is-general-position-3.md)

## Proof depends on

- [Projective space of a vector space over a division ring](../projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Sources

- M. Berger, [*Geometry I*](https://doi.org/10.1007/978-3-540-93815-6), Springer, 1987, §4.4, Definition 4.4.1, pp. 113–114.
- P. Samuel, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-3896-6), Springer, 1988, Ch. I, §7, pp. 16–17.

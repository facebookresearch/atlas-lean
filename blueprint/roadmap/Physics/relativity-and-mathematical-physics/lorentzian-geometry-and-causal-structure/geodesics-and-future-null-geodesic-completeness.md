# Geodesics and future null geodesic completeness

**Definition.** A spacetime is future null geodesically complete if every future-directed null geodesic extends to all positive values of its affine parameter.

Let $(M, g, T)$ be a [spacetime](spacetime.md) with [Levi-Civita connection](levi-civita-connection-of-a-lorentzian-metric.md) $\nabla$.

1. A geodesic is a smooth curve $\gamma \colon I \to M$ on an interval $I$ with $\nabla_{\gamma'} \gamma' = 0$; its parameter is an affine parameter. Since $g(\gamma', \gamma')$ is constant along a geodesic, a geodesic is timelike, null or spacelike throughout; it is a future-directed null geodesic if each $\gamma'(t)$ is future-directed and null. For every $p \in M$ and $v \in T_p M$ there is a unique maximal geodesic $\gamma_v$ with $\gamma_v(0) = p$ and $\gamma_v'(0) = v$, defined on an open interval containing $0$.
2. A future-directed null geodesic $\gamma \colon [0, b) \to M$, $0 < b \le \infty$, is future complete if it extends to a geodesic on $[0, \infty)$; it is future incomplete otherwise. Completeness does not depend on the affine parameter, since any two differ by $\lambda \mapsto c \lambda + d$ with $c > 0$.
3. $M$ is future null geodesically complete if, for every $p \in M$ and every future-directed null $v \in T_p M$, $\gamma_v$ is defined on $[0, \infty)$. It is future null geodesically incomplete otherwise: some future-directed null geodesic cannot be extended to arbitrarily large values of its affine parameter.

## Depends on

- [Spacetime](spacetime.md)
- [Levi-Civita connection of a Lorentzian metric](levi-civita-connection-of-a-lorentzian-metric.md)

## Proof depends on

None.

## Sources

- G. J. Galloway, "Notes on Lorentzian causality", lecture notes, ESI-EMS-IAMP Summer School on Mathematical Relativity, Vienna, 2014, Subsection 1.3 (geodesics, eq. (1.10), local existence and uniqueness, Proposition 1.2; geodesics have constant causal character) and Section 7, Theorem 7.1 (future null geodesic incompleteness). https://www.math.miami.edu/~galloway/vienna-course-notes.pdf
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.6 (null geodesic incompleteness: some null geodesic cannot be continued in the future to an arbitrarily large value of its affine parameter). https://doi.org/10.1103/RevModPhys.92.045004

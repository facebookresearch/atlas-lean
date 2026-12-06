# Synthetic projective plane

A synthetic projective plane is an incidence structure $(\mathcal{P}, \mathcal{L}, I)$ of points and lines in which every two distinct points lie on a unique line, every two distinct lines meet in a unique point, and there exist four points with no three collinear.

Let $\mathcal{P}$ and $\mathcal{L}$ be disjoint sets and let $I \subseteq \mathcal{P} \times \mathcal{L}$ be an incidence relation. The triple $(\mathcal{P}, \mathcal{L}, I)$ is a **projective plane** if the following axioms hold:

1. For all distinct $P, Q \in \mathcal{P}$, there exists a unique line $\ell \in \mathcal{L}$ such that $(P, \ell) \in I$ and $(Q, \ell) \in I$.
2. For all distinct $\ell, m \in \mathcal{L}$, there exists a unique point $P \in \mathcal{P}$ such that $(P, \ell) \in I$ and $(P, m) \in I$.
3. There exist four pairwise distinct points $A, B, C, D \in \mathcal{P}$ such that no line $\ell \in \mathcal{L}$ is incident with three of them.

From these axioms every line is incident with at least three distinct points, and every point is incident with at least three distinct lines. If one line has finite cardinality $q + 1$ with $q \ge 2$, then every line has $q + 1$ points, every point lies on $q + 1$ lines, and $|\mathcal{P}| = |\mathcal{L}| = q^2 + q + 1$; the integer $q$ is the **order** of the finite projective plane.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Hartshorne, *Foundations of Projective Geometry*, W. A. Benjamin, 1967, Ch. 1, §1, pp. 4–7.
- H. S. M. Coxeter, [*Projective Geometry*](https://doi.org/10.1007/978-1-4612-6385-2), 2nd ed., Springer, 1987, Ch. 2, §2.1, pp. 13–15.

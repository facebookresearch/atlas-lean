# Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations

Around any semisimple point $p$ of a Frobenius manifold $M$, the idempotent tangent vector fields commute and integrate to Dubrovin's canonical coordinates $(u_1, \dots, u_N)$, in which the metric $\eta$ is diagonal and its rotation coefficients satisfy the Darboux–Egoroff system.

A point $p \in M$ is **semisimple** if the Frobenius algebra $(T_p M, \circ_p)$ is semisimple (has no nonzero nilpotents), equivalently admits a basis of pairwise orthogonal idempotents $\pi_1, \dots, \pi_N$ with $\pi_i \circ \pi_j = \delta_{ij} \pi_i$.

**Theorem (Dubrovin 1996).** On any open neighborhood $U \subseteq M$ of semisimple points:

1. **Canonical coordinates**: the idempotent vector fields satisfy $[\pi_i, \pi_j] = 0$, so there exist local holomorphic coordinates $(u_1, \dots, u_N)$ unique up to permutation and additive constants such that $\partial_{u_i} \circ \partial_{u_j} = \delta_{ij} \partial_{u_i}$, with identity $e = \sum_{i=1}^N \partial_{u_i}$ and Euler vector field $E = \sum_{i=1}^N u_i \partial_{u_i}$ (up to additive shifts);
2. **Diagonal Egoroff metric**: the flat metric is diagonal in canonical coordinates, $\eta(\partial_{u_i}, \partial_{u_j}) = \delta_{ij} \eta_{ii}(u)$ with $\eta_{ii}(u) = \partial_{u_i} \theta(u)$ for a single potential function $\theta$ (so $\partial_j \eta_{ii} = \partial_i \eta_{jj}$);
3. **Darboux–Egoroff equations**: defining the symmetric **rotation coefficients** $\gamma_{ij} := \frac{\partial_{u_j} \sqrt{\eta_{ii}}}{\sqrt{\eta_{jj}}} = \gamma_{ji}$ ($i \ne j$), flatness of $\eta$ and homogeneity of $E$ are equivalent to

$$\partial_{u_k} \gamma_{ij} = \gamma_{ik} \gamma_{kj} \quad (i, j, k \text{ distinct}), \qquad \sum_{k=1}^N \partial_{u_k} \gamma_{ij} = 0, \qquad \sum_{k=1}^N u_k \partial_{u_k} \gamma_{ij} = -\gamma_{ij}.$$

## Depends on

- [Dubrovin Frobenius manifold](dubrovin-frobenius-manifold.md)
- [Dubrovin's deformed flat connection on $TM \times \mathbb{C}^*$](dubrovin-deformed-flat-connection.md)

## Proof depends on

- [Dubrovin Frobenius manifold](dubrovin-frobenius-manifold.md)
- [Dubrovin's deformed flat connection on $TM \times \mathbb{C}^*$](dubrovin-deformed-flat-connection.md)

## Sources

- B. Dubrovin, *Geometry of 2D topological field theories*, Lecture Notes in Mathematics 1620, Springer, 1996, Lecture 3, Theorem 3.1 and Proposition 3.3, pp. 188–202, [https://doi.org/10.1007/BFb0094793](https://doi.org/10.1007/BFb0094793).
- Y. I. Manin, *Frobenius Manifolds, Quantum Cohomology, and Moduli Spaces*, AMS, 1999, Chapter I, §3.3, pp. 42–47, [https://doi.org/10.1090/coll/047](https://doi.org/10.1090/coll/047).

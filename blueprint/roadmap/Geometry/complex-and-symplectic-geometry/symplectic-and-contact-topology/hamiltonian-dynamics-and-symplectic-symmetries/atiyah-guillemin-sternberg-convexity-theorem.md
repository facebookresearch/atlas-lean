# Atiyah–Guillemin–Sternberg convexity theorem

The image of a compact connected symplectic manifold under the moment map of a Hamiltonian torus action is a convex polytope equal to the convex hull of the images of its fixed points, and all moment fibers are connected.

Let $(M, \omega)$ be a compact connected symplectic manifold of dimension $2n$ ($n \ge 1$) carrying a Hamiltonian action of a compact $k$-torus $T^k$ ($k \ge 1$) with moment map $\mu : M \to \mathfrak t^*$. Denote by $M^{T^k} = \{p \in M : g \cdot p = p \text{ for all } g \in T^k\}$ the fixed-point locus, which has finitely many connected components $F_1, \dots, F_m$ on each of which $\mu$ takes a constant value $c_j = \mu(F_j) \in \mathfrak t^*$.

1. For every $\eta \in \mathfrak t^*$, the level set $\mu^{-1}(\eta)$ is connected (possibly empty).

2. The moment image $\mu(M) \subset \mathfrak t^*$ is a compact convex polytope, equal to the convex hull of the fixed-point images:

    $$
    \mu(M) = \operatorname{conv}\!\bigl(\mu(M^{T^k})\bigr) = \operatorname{conv}\{c_1, \dots, c_m\}.
    $$

## Depends on

- [Hamiltonian Lie group actions and equivariant moment maps](hamiltonian-group-action-and-moment-map.md)
- [Morse–Bott property of Hamiltonian torus moment components](morse-bott-property-of-torus-moment-components.md)

## Proof depends on

- [Morse–Bott property of Hamiltonian torus moment components](morse-bott-property-of-torus-moment-components.md)

## Expansion

Derived here, not stated in the sources: both compactness and connectedness of $M$ are needed. On a disconnected union of two $2$-spheres with disjoint moment intervals, convexity fails, and on noncompact $\mathbb C$ with quadratic moment map, boundedness fails.

## Sources

- M. F. Atiyah, *Convexity and commuting Hamiltonians*, Bull. London Math. Soc. 14 (1982), 1–15, Theorem 1, [doi:10.1112/blms/14.1.1](https://doi.org/10.1112/blms/14.1.1).
- V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67 (1982), 491–513, Theorem 4.9, [doi:10.1007/BF01398933](https://doi.org/10.1007/BF01398933).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.5 (Atiyah–Guillemin–Sternberg convexity theorem).

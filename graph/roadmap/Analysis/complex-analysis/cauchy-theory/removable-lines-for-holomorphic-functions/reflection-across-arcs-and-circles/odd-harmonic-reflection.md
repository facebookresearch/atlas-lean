# Odd reflection of a harmonic function with zero real-axis data

Let $U$ be a plane domain invariant under conjugation. Suppose a real function $u$ on $U\cap\{\operatorname{Im}z\ge0\}$ is continuous there, harmonic on $U\cap\{\operatorname{Im}z>0\}$, and zero on $U\cap\mathbb R$. The function on all of $U$ which keeps these values and sets $F(z)=-u(\bar z)$ when $\operatorname{Im}z<0$ is harmonic.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Real axis](../real-axis.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Harmonic At comp linear Isometry Equiv iff](../../../../potential-theory/fundamental-solutions-of-the-laplacian/harmonic-at-comp-linear-isometry-equiv-i.md): conjugation is an isometry of the underlying real plane.
- [Linear combinations of harmonic functions are harmonic](../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): negating the reflected function preserves harmonicity on the lower side.
- [Continuity of odd reflection across the real axis](continuity-of-odd-reflection.md)
- [Cancellation of semicircle means on the axis of odd reflection](../cancellation-of-semicircle-means-on-the-axis-of-odd-reflection.md)

## Expansion


The reflected function is continuous, and the two semicircle integrals cancel on sufficiently small circles centered on the real axis, giving the mean value zero there. Attach Lebl’s local circle mean-value criterion (§7.2.2, Theorem 7.2.5, p. 177): the forward implication supplies the mean-value identity away from the axis, and the converse gives harmonicity on the whole domain.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.3.2, Theorem 7.3.3 and its proof, p. 186; §7.2.2, Theorem 7.2.5, p. 177.

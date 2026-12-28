# Homological spectral radius on the sphere product

For a positive integer $q$, let $f$ be a continuous self-map of the
[sphere product](sphere-product-for-the-entropy-example.md) $X_q=S^1\times(S^2)^{q+1}$.
For each integer $n\ge 0$, write $f_{*,n}$ for the endomorphism of the real
singular homology group $H_n(X_q;\mathbb R)$ induced by $f$.

The **homological spectral radius** $\rho(f)$ is the supremum of
$\sqrt{a^2+b^2}$ over all real pairs $(a,b)$ for which some degree $n\ge 0$
admits classes $u,v\in H_n(X_q;\mathbb R)$, not both zero, satisfying

$$
f_{*,n}u=au-bv,\qquad f_{*,n}v=bu+av.
$$

## Depends on

- [The sphere product for the entropy example](sphere-product-for-the-entropy-example.md)
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Singular homology functor](../../../Topology/algebraic-topology/homology-cohomology/singular-homology-functor.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

None.

## Sources

- ATLAS, [*A noninvertible C¹ map with zero entropy and homological growth, as a statement*](https://github.com/facebookresearch/atlas-lean/commit/8921593030753227e20a368fc267728b461bc88c) (9 December 2026, lines 3–5, real equations defining $\rho$).

# The skew left brace induced by a regular subgroup

Let $A$ be a group with identity $1$, possibly infinite or nonabelian. In its holomorph
write $(f,a)(g,b)=(fg,a f(b))$ for $f,g\in\operatorname{Aut}(A)$ and $a,b\in A$, with
$g$ applied first in $fg$. Let $H$ be a subgroup acting regularly on $A$: for every
$x\in A$, exactly one $(f,a)\in H$ satisfies $a f(x)=1$.

For each $a\in A$, let $(f_a,a)$ be the unique element of $H$ with second coordinate
$a$. Transporting the group law of $H$ to $A$ by the second projection gives the law

$$
a\circ b=a f_a(b).
$$

The map $a\mapsto(f_a,a)$ is a group isomorphism from $(A,\circ)$ to $H$. Together with
the original multiplication this law makes $A$ a skew left brace: for all $a,b,c\in A$,

$$
a\circ(bc)=(a\circ b)a^{-1}(a\circ c),
$$

where the inverse is for the original multiplication.

## Depends on

- [The second projection of a regular subgroup of the holomorph](second-projection.md), for the unique pair over $a$.
- [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md)
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Skew brace](../is-skew-brace.md)

## Proof depends on

- [The second projection of a regular subgroup of the holomorph](second-projection.md), for the bijection used to transport multiplication.
- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), for the second coordinate of the product.
- [Automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphism-group.md), for multiplicativity of $f_a$.
- [Cancelling an interior inverse pair](../../../../GroupTheory/group-basics/group-operations-and-identities/cancellation-with-inverses/cancelling-an-interior-inverse-pair.md)

## Sources

- [The lambda maps and the holomorph construction](README.md#the-lambda-maps-and-the-holomorph-construction)

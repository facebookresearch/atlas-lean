# The regular subgroup of a skew left brace

Let $(A,\cdot,\circ)$ be a skew left brace. Both operations are group laws, and
$a\circ(bc)=(a\circ b)a^{-1}(a\circ c)$, with juxtaposition and inversion for the
first group. Write $1$ for its identity and set $\lambda_a(b)=a^{-1}(a\circ b)$.

Use the holomorph of the first group with product $(f,a)(g,b)=(fg,a f(b))$ and action
$(f,a)\cdot x=a f(x)$, where $f,g$ are automorphisms and $fg$ applies $g$ first.
Then

$$
H_\circ=\{(\lambda_a,a):a\in A\}
$$

is a subgroup of the holomorph and acts regularly: for every $x\in A$ exactly one
element of $H_\circ$ sends $x$ to $1$. No finiteness or commutativity is assumed.

## Depends on

- [Skew brace](../is-skew-brace.md)
- [The lambda homomorphism of a skew left brace](lambda-homomorphism.md), for the automorphisms $\lambda_a$.
- [Holomorph of a group](../../../../GroupTheory/automorphisms/automorphism-groups/elementary-examples-and-holomorphs/holomorph-of-a-group.md)
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md)
- [Group action](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [The lambda homomorphism of a skew left brace](lambda-homomorphism.md), for composition of the first coordinates.
- [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md), with coordinates exchanged.
- [The image of a group homomorphism is a subgroup](../../../../GroupTheory/group-basics/homomorphism-image-subgroup.md)
- [Group](../../../../GroupTheory/group-basics/group.md), for unique solvability of $a\circ x=1$ in $a$.

## Sources

- [The lambda maps and the holomorph construction](README.md#the-lambda-maps-and-the-holomorph-construction)

# Recognition of a group as the direct product of two normal subgroups

Let $H_1$ and $H_2$ be subgroups of a group $G$. The map $H_1 \times H_2 \to G$, $(h_1, h_2) \mapsto h_1h_2$, from the [direct product](direct-product-of-groups.md) is an isomorphism of groups if and only if

1. $G = H_1H_2$,
2. $H_1 \cap H_2 = \{1\}$, and
3. $H_1$ and $H_2$ are both [normal](../normal-subgroup.md) in $G$.

When conditions 2 and 3 hold, [every element of $H_1$ commutes with every element of $H_2$](commuting-elements-of-disjoint-normal-subgroups.md); this makes the map a homomorphism, condition 2 makes it injective and condition 1 makes it surjective.

## Expansion

Statement prerequisites:

- [Direct product of two groups](direct-product-of-groups.md)
- [Normal subgroup](../normal-subgroup.md)
- [Subgroup](../subgroup.md)
- [Isomorphism of groups](../homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

Proof prerequisites:

- [Elements of two normal subgroups with trivial intersection commute](commuting-elements-of-disjoint-normal-subgroups.md)
- [A homomorphism from a group is injective if and only if its kernel is trivial](../homomorphisms-and-isomorphism-theorems/injective-iff-trivial-kernel.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Propositions 1.50 and 1.51.

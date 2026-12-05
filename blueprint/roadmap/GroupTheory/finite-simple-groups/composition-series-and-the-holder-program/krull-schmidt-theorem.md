# Krull–Schmidt theorem for finite groups

Let $G$ be a finite group that is the internal direct product of indecomposable subgroups $G_1, \ldots, G_s$ and also of indecomposable subgroups $H_1, \ldots, H_t$:

$$
G = G_1 \times \cdots \times G_s = H_1 \times \cdots \times H_t.
$$

Then $s = t$, and after renumbering the $H_j$ one has $G_i \cong H_i$ for all $i$. Moreover, for each $r$ with $0 \le r \le s$ the numbering can be chosen so that also $G = G_1 \times \cdots \times G_r \times H_{r+1} \times \cdots \times H_s$.

The finiteness hypothesis can be replaced by the ascending and descending chain conditions on subgroups, as Milne remarks.

This node is still to be broken down.

## Depends on

- [Indecomposable group](indecomposable-group.md), for indecomposable subgroups
- [Recognition of a group as the direct product of two normal subgroups](../../group-basics/products-and-standard-examples/internal-direct-product-criterion.md), for internal direct products of subgroups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for the factors of an internal direct product, which are normal

## Proof depends on

- [Indecomposable group](indecomposable-group.md), for the exchange of indecomposable factors

## Expansion

A good expansion follows a published proof, cited at a pinned edition after checking it (Milne refers to Rotman, *An Introduction to the Theory of Groups*, 4th ed., Theorem 6.36), with pages for:

- normal endomorphisms of a group (endomorphisms commuting with all inner automorphisms) and the fact that the projections of an internal direct product onto its factors are normal endomorphisms;
- Fitting's lemma for a finite group: a normal endomorphism of a finite indecomposable group is either an automorphism or nilpotent;
- if a sum of normal nilpotent endomorphisms of a finite indecomposable group is an endomorphism, it is nilpotent;
- the exchange step: for each $i$ there is $j$ with $G_i \cong H_j$ and $G = H_j \times \prod_{k \ne i} G_k$, from which the statement follows by induction on $r$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 6.31, p. 98 (with the proof referred to Rotman), and Remark 6.33(a), p. 99.

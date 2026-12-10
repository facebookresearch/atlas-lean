# Admissible representations for a regular ring of periods

Let `G` be a topological
group, `F` a topological field, and `B` a commutative topological `F`-algebra with jointly
continuous action `act`. Regularity comprises the domain hypothesis, invariants in the
fraction field already belonging to `B`, and invertibility of every nonzero element spanning
a stable `F`-line. Then `E = B^G` is a field. For every finite-dimensional continuous
representation the comparison map is injective, its periods are finite-dimensional over
`E`, and their dimension is at most the representation's dimension, with equality exactly
when the comparison map is an isomorphism, equivalently when it is admissible.

The representations carry the topology induced from finite-basis coordinates over `F`.
`continuousCategoryCompatibility` identifies this topology with `moduleTopology`, verifies
that every linear intertwiner is continuous, and checks subspaces, quotients, sums and
tensors. It identifies the algebraic dual with the continuous dual by evaluation, as a
homeomorphism for their finite-dimensional induced topologies, intertwining the
contragredient actions and asserting joint continuity of the continuous dual action.
Thus the full-subcategory presentation retains exactly the continuous morphisms and its
dual operation is the continuous dual.

Admissible continuous representations are closed under subobjects, quotients, finite direct
sums, tensors and continuous duals. Their periods functor is additive, exact and faithful;
its canonical tensor and dual comparison maps are isomorphisms.
`continuousDualComparison` supplies the continuous dual representation, its equivariant
homeomorphism from the algebraic dual, and an isomorphism `κ` satisfying
`κ ∘ D_B(e) = periodsDual`. This equation identifies the continuous evaluation comparison,
rather than merely the two dual spaces. Exactness is stated on
short exact sequences in this continuous category. Zero and binary sums express closure
under finite sums. The monoidal tensorator and unit map are the canonical periods maps.
No completeness or normed-field hypothesis is imposed.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, draft dated 2022-05-26, §3.1, Definitions 3.9–3.13, Remark 3.10, and Theorem 3.14 (1)–(2). The topology-compatibility clauses, the full-subcategory packaging and the monoidal tensorator and unit data are this formulation's specification and are not credited to the source.

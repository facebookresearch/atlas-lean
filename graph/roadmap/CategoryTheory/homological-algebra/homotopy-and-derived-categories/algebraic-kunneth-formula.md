# Algebraic Künneth formula for chain complexes of free abelian groups: the homology of a tensor product, up to a Tor term, is the tensor product of the homologies

Let $C$ and $C'$ be chain complexes of free abelian groups, and let $C \otimes C'$ be their tensor product chain complex. For every $n$ there is a short exact sequence

$$0 \to \bigoplus_{i+j=n} H_i(C) \otimes H_j(C') \to H_n(C \otimes C') \to \bigoplus_{i+j=n-1} \operatorname{Tor}(H_i(C), H_j(C')) \to 0,$$

natural in $C$ and $C'$, whose first map sends $[z] \otimes [z']$ to $[z \otimes z']$; this sequence splits.

## Proof sketch

Let $Z_n$ and $B_n$ be the cycles and boundaries of $C$; subgroups of free abelian groups are free. View $Z$ and $B$ as complexes with zero differential; the sequence $0 \to Z \to C \to B[-1] \to 0$ splits degreewise because $B$ is free, so it stays exact after tensoring with $C'$. Tensoring with free groups is exact, so $H(Z \otimes C') = Z \otimes H(C')$ and similarly for $B$. The long exact homology sequence has connecting map induced by $B \to Z$; its cokernel is $H(C) \otimes H(C')$ by right exactness of tensor, and its kernel is $\operatorname{Tor}(H(C), H(C'))$ via the free resolution $0 \to B \to Z \to H(C) \to 0$. For the splitting, extend $Z_n \to H_n(C)$ over $C_n = Z_n \oplus B'_n$ (likewise for $C'$), giving a chain map $C \otimes C' \to H(C) \otimes H(C')$ that retracts the first map.

## Depends on

- [Chain complexes](../complexes-and-homology/chain-complex.md) over $\mathbb Z$ for $C$ and $C'$.
- [Free modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) over $\mathbb Z$: the chain groups with their finite-support integer coordinates in a basis.
- [Homology modules](../split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md) for the groups of cycle classes.
- [The tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md) over $\mathbb Z$ for the pairing of homology classes.
- [Tensor product of homological complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md) for the middle term.
- [Tor by deriving the first tensor factor](../resolutions-and-derived-functors/ext-and-tor/category-theory-tor-prime.md) in degree one for the groups $\operatorname{Tor}(H_i(C),H_j(C'))$.
- [External direct sums](../../../Algebra/graded-structures/the-external-direct-sum/statement.md) over the two sets of bidegrees.
- [Summand inclusions](../../../Algebra/graded-structures/the-external-direct-sum/inclusion-of-a-summand.md) for the first map on each bidegree.
- [Short exact complexes](../complexes-and-homology/exact-sequences-and-diagram-lemmas/short-exact-complexes/statement.md) for exactness of the displayed sequence.
- [Splittings of short complexes](../complexes-and-homology/exact-sequences-and-diagram-lemmas/short-complex-splitting.md) for the retraction of the injection and the section of the surjection.

## Proof depends on

- [The short exact sequence of complexes of cycles, chains and outgoing images](../complexes-and-homology/homology-sequences-and-functoriality/the-canonical-cycles-term-and-outgoing-image-com/cycles-complex-sequence-short-exact.md) for $Z$, $C$ and $B[-1]$.
- [The short exact sequence of boundaries, cycles and homology](../complexes-and-homology/homology-sequences-and-functoriality/cycles-and-homology-sequences-for-every-complex/boundaries-cycles-homology-sequence-shor.md) for the resolution of $H_i(C)$.
- [Submodules of free modules over a principal ideal domain are free](../../../RingTheory/modules/submodules-of-projective-modules-over-a-principa/submodule-of-is-principal-ideal-ring.md) for the cycle and boundary subgroups.
- [Modules with a basis are projective](../../../Algebra/modules/finite-presentations-of-modules/module-cat-projective-of-free.md) for free abelian groups.
- [A short exact sequence with projective last term splits](../complexes-and-homology/exact-sequences-and-diagram-lemmas/short-exact-splitting-of-projective.md) for the degreewise sequences with free quotient.
- [Free semimodules are flat](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/module-flat-of-free.md) for $Z_i$ and $B_i$.
- [Exactness of tensoring with a flat module](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md) for the homology with these coefficients.
- [Exactness of the six-term segments of the long exact homology sequence](../complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md) at the connecting maps.
- [Right exactness of tensoring](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md) for the image and kernel in the tensored resolution.
- [Tensor products of surjections](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md) for the last arrow of that resolution after tensoring.
- [Canonical comparison of homology computed with two projective resolutions](../resolutions-and-derived-functors/projective-and-injective-resolutions/resolution-comparison/homology-comparison-iso.md) for independence of $\operatorname{Tor}(H,G)$ from the free resolution of $H$, with functor $-\otimes G$ and degree one.
- [Splitting a short exact sequence from a retraction](../../../Algebra/not-yet-classified/projective-splitting/splitting-of-is-split-mono.md) for the first map of the Künneth sequence.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.

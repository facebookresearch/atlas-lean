# Algebraic Künneth formula for chain complexes of free abelian groups: the homology of a tensor product, up to a Tor term, is the tensor product of the homologies

Let $C$ and $C'$ be chain complexes of free abelian groups, and let $C \otimes C'$ be their tensor product chain complex. For every $n$ there is a short exact sequence

$$0 \to \bigoplus_{i+j=n} H_i(C) \otimes H_j(C') \to H_n(C \otimes C') \to \bigoplus_{i+j=n-1} \operatorname{Tor}(H_i(C), H_j(C')) \to 0,$$

natural in $C$ and $C'$, whose first map sends $[z] \otimes [z']$ to $[z \otimes z']$; this sequence splits.

## Proof sketch

Let $Z_n$ and $B_n$ be the cycles and boundaries of $C$; subgroups of free abelian groups are free. View $Z$ and $B$ as complexes with zero differential; the sequence $0 \to Z \to C \to B[-1] \to 0$ splits degreewise because $B$ is free, so it stays exact after tensoring with $C'$. Tensoring with free groups is exact, so $H(Z \otimes C') = Z \otimes H(C')$ and similarly for $B$. The long exact homology sequence has connecting map induced by $B \to Z$; its cokernel is $H(C) \otimes H(C')$ by right exactness of tensor, and its kernel is $\operatorname{Tor}(H(C), H(C'))$ via the free resolution $0 \to B \to Z \to H(C) \to 0$. For the splitting, extend $Z_n \to H_n(C)$ over $C_n = Z_n \oplus B'_n$ (likewise for $C'$), giving a chain map $C \otimes C' \to H(C) \otimes H(C')$ that retracts the first map.

## Expansion

- Define direct sum of abelian groups (Hatcher, Section 3.B, p. 274).
- Define tensor product of abelian groups (Hatcher, Section 3.A, p. 262).
- Define split short exact sequence of abelian groups (Hatcher, Section 3.B, p. 274).
- Prove that every subgroup of a free abelian group is free abelian (used without proof in Hatcher, Section 3.B, proof of Theorem 3B.5, p. 274).
- Prove that a short exact sequence $0 \to A \to B \to F \to 0$ of abelian groups with $F$ free abelian splits (used without proof in Hatcher, Section 3.B, proof of Theorem 3B.5, p. 274).
- Prove that tensoring a degreewise split short exact sequence of chain complexes of abelian groups with any [chain complex](../complexes-and-homology/cochain-complex.md) of abelian groups gives a short exact sequence of chain complexes (used without proof in Hatcher, Section 3.B, proof of Theorem 3B.5, p. 274).
- Prove that the short exact sequence of the statement is natural in $C$ and $C'$ (stated without proof in Hatcher, Section 3.B, proof of Theorem 3B.5, p. 275).

## Depends on

- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Tensor product of homological complexes](../complexes-and-homology/tensor-product-chain-complexes.md)
- [Homology of a chain complex](../classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [$\operatorname{Tor}(H, G)$ of abelian groups: the first homology group of $F \otimes G$ for a free resolution $F$ of $H$](tor-abelian-groups.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../complexes-and-homology/long-exact-homology-sequence.md)
- [Right exactness of tensor products](../../../LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)
- [Canonical isomorphisms $H_n(F \otimes G) \cong H_n(F' \otimes G)$ for any two free resolutions $F$ and $F'$ of $H$](tor-independent-of-free-resolution.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.

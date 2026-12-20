# Algebraic Künneth formula for chain complexes of free abelian groups: the homology of a tensor product, up to a Tor term, is the tensor product of the homologies

Let $C$ and $C'$ be chain complexes of free abelian groups, and let $C \otimes C'$ be their tensor product chain complex. For every $n$ there is a short exact sequence

$$0 \to \bigoplus_{i+j=n} H_i(C) \otimes H_j(C') \to H_n(C \otimes C') \to \bigoplus_{i+j=n-1} \operatorname{Tor}(H_i(C), H_j(C')) \to 0,$$

natural in $C$ and $C'$, whose first map sends $[z] \otimes [z']$ to $[z \otimes z']$; this sequence splits.

## Proof sketch

Let $Z_n$ and $B_n$ be the cycles and boundaries of $C$; subgroups of free abelian groups are free. View $Z$ and $B$ as complexes with zero differential; the sequence $0 \to Z \to C \to B[-1] \to 0$ splits degreewise because $B$ is free, so it stays exact after tensoring with $C'$. Tensoring with free groups is exact, so $H(Z \otimes C') = Z \otimes H(C')$ and similarly for $B$. The long exact homology sequence has connecting map induced by $B \to Z$; its cokernel is $H(C) \otimes H(C')$ by right exactness of tensor, and its kernel is $\operatorname{Tor}(H(C), H(C'))$ via the free resolution $0 \to B \to Z \to H(C) \to 0$. For the splitting, extend $Z_n \to H_n(C)$ over $C_n = Z_n \oplus B'_n$ (likewise for $C'$), giving a chain map $C \otimes C' \to H(C) \otimes H(C')$ that retracts the first map.

## Expansion

A good expansion of this node links each result it uses: Chain complex of modules over a ring $R$ (of abelian groups when $R = \mathbb{Z}$); Direct sum $\bigoplus_\alpha A_\alpha$ of a family of abelian groups, with the summand inclusions $A_\beta \to \bigoplus_\alpha A_\alpha$; Free abelian group on a set: the abelian group of finite formal integer linear combinations of its elements, which form a basis; Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries; Split short exact sequence of modules over a ring $R$ (of abelian groups when $R = \mathbb{Z}$): a short exact sequence $0 \to A \to B \to C \to 0$ whose surjection has a right inverse homomorphism; Tensor product M ⊗_R N of modules over a commutative ring: the module through which every R-bilinear map from M × N factors uniquely; Tor(H, G) of abelian groups: the first homology group of F ⊗ G for a free resolution F of H; Every free module over a commutative ring is flat; A short exact sequence of abelian groups $0 \to A \to B \to F \to 0$ with $F$ free abelian splits; Every subgroup of a free abelian group is free abelian; Tensor product is right exact: M ⊗_R − carries an exact sequence N' → N → N'' → 0 to an exact sequence; $\operatorname{Tor}(H, G)$ of abelian groups does not depend, up to canonical isomorphism, on the choice of free resolution of $H$.

## Depends on

- [Tensor product of homological complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.

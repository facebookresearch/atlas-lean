# The cube-bundle identity for consecutive multiplication maps

Let $p:A\to S$ be a commutative group scheme with identity section $e:S\to A$, and let $L$ be a line bundle on $A$. For each integer $m$, write $[m]:A\to A$ for multiplication by $m$. Given any integer $n$, define $\chi_n:A\to A^3$ by $x\mapsto(x,-x,[n]x)$. The cube-bundle formula induces the isomorphism of line bundles on $A$

$$
[n+1]^*L\simeq (\chi_n^*C_3(L))^\vee\otimes([n]^*L)^{\otimes 2}\otimes([n-1]^*L)^\vee\otimes(p^*e^*L)^\vee\otimes L\otimes[-1]^*L,
$$

where $C_3(L)$ is the cube bundle in Moret-Bailly’s sign convention and $(-)^\vee$ denotes the dual line bundle. The map is obtained by expanding $\chi_n^*C_3(L)$, substituting the group-law expressions for $m_I\circ\chi_n$, and isolating $[n+1]^*L$ by reordering tensor factors and evaluating dual pairs. It is natural under isomorphisms of $L$, and the map for a tensor product of two line bundles is the tensor product of their maps under the natural identifications. It commutes with pullback along any homomorphism $A'\to A$ of commutative group schemes over $S$. For $L=\mathcal O_A$, it takes the canonical trivializing section on the left to the one on the right. No cubist structure or rigidification of $L$ is required.

## Depends on

- [The cube bundle of a line bundle](cube-bundle-of-a-line-bundle.md)

## Proof depends on

None.

## Sources

- L. Moret-Bailly, Pinceaux de variétés abéliennes, Astérisque 129 (1985), https://www.numdam.org/item/AST_1985__129__1_0/: Chapter I, Lemma 5.5.1, (5.5.1.1), pp. 29–30.

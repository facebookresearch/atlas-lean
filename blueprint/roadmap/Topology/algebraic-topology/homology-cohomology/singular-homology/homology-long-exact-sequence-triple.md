# Long exact sequence of a triple: for subspaces $B \subseteq A \subseteq X$, $\cdots \to H_n(A, B) \to H_n(X, B) \to H_n(X, A) \to H_{n-1}(A, B) \to \cdots$ is exact in singular homology

Let $X$ be a topological space and $B \subseteq A \subseteq X$ subspaces. In integral relative singular homology, the sequence
$$\cdots \to H_n(A, B) \to H_n(X, B) \to H_n(X, A) \xrightarrow{\ \delta\ } H_{n-1}(A, B) \to H_{n-1}(X, B) \to \cdots$$
is exact. Here the first two maps are induced by the inclusions of pairs $(A, B) \to (X, B)$ and $(X, B) \to (X, A)$, and $\delta$ is the connecting homomorphism $H_n(X, A) \to H_{n-1}(A)$ of the pair $(X, A)$ followed by the map $H_{n-1}(A) \to H_{n-1}(A, B)$ induced by inclusion.

## Proof sketch

The inclusions $C_*(B) \subseteq C_*(A) \subseteq C_*(X)$ give a short exact sequence of chain complexes $0 \to C_*(A)/C_*(B) \to C_*(X)/C_*(B) \to C_*(X)/C_*(A) \to 0$, by the third isomorphism theorem for groups. The long exact sequence in homology of a short exact sequence of chain complexes gives the exact sequence. Computing its connecting homomorphism by the zig-zag recipe shows it is $\delta$: a relative cycle in $C_n(X)$ has boundary in $C_{n-1}(A)$, read modulo $C_{n-1}(B)$.

## Expansion

A good expansion of this node links each result it uses: Third isomorphism theorem for groups: for normal subgroups N ⊆ K of G, K/N is normal in G/N and (G/N)/(K/N) ≅ G/K.

## Depends on

- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Long exact sequence of a pair in singular homology](homology-long-exact-sequence-pair.md)
- [Relative singular homology of a pair of spaces](relative-homology.md)
- [Homomorphisms $f_*\colon H_n(X, A; G) \to H_n(Y, B; G)$ induced on relative singular homology by a continuous map of pairs $f\colon (X, A) \to (Y, B)$](relative-homology-induced-homomorphism.md)

## Proof depends on

- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)
- [Short exact sequence of chain complexes of $R$-modules](../../../../Algebra/modules/short-exact-sequence-chain-complexes.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.

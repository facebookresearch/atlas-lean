# Relative singular homology of a pair of spaces

Let $X$ be a topological space and $A \subseteq X$ a subspace. The chain map induced by the inclusion $A \hookrightarrow X$ identifies the singular chain complex $C_\bullet(A)$ with a subcomplex of $C_\bullet(X)$: each $C_n(A)$ is the subgroup of $C_n(X)$ spanned by the singular simplices with image in $A$, and $\partial$ maps $C_n(A)$ into $C_{n-1}(A)$. Hence $\partial$ induces boundary maps $C_n(X)/C_n(A) \to C_{n-1}(X)/C_{n-1}(A)$, giving the quotient chain complex $C_\bullet(X, A) = C_\bullet(X)/C_\bullet(A)$. The *relative homology groups* $H_n(X, A)$, with integer coefficients, are the homology groups of $C_\bullet(X, A)$.

## Construction

The singular simplices of A form a subbasis of those of X, and the alternating boundary preserves their span. The degreewise cokernel is the stated quotient group, and its induced differential is exactly the quotient boundary. Mapping cycles by a map of pairs descends to the homology quotient.

The integral comparisons specialize the native singular chain construction to the category of abelian groups and a universe lift of the integer group. They identify its unnormalized simplex summands, alternating differential, and continuous-map action with the displayed classical complex. For a literal subspace, the native inclusion has exactly the simplex subbasis above; the categorical cokernel comparison identifies the relative chain object with this quotient.

The homology comparison then identifies every induced map with the map on cycle classes, including degree zero. The native empty-pair natural isomorphism identifies the absolute singular homology functor with the relative construction for its empty source. This source is PEmpty; a literal empty subtype is canonically isomorphic to it as a pair, rather than definitionally equal.

## Depends on

- [The integral absolute and relative induced-map dictionary](integral-native-model-comparisons/integral-relative-homology-map-dictionary.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Chain complexes of abelian groups](../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/chain-complex.md)
- [Homology of a chain complex](../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/homology-group-chain-complex.md)
- [Quotient chain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/quotient-chain-complex.md)

## Proof depends on

- [The short exact singular chain sequence of a pair](singular-chains-and-homology/singular-chain-pair-short-exact.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1, relative singular homology.

# Relative singular homology of a pair of spaces

Let $X$ be a topological space and $A \subseteq X$ a subspace. The chain map induced by the inclusion $A \hookrightarrow X$ identifies the singular chain complex $C_\bullet(A)$ with a subcomplex of $C_\bullet(X)$: each $C_n(A)$ is the subgroup of $C_n(X)$ spanned by the singular simplices with image in $A$, and $\partial$ maps $C_n(A)$ into $C_{n-1}(A)$. Hence $\partial$ induces boundary maps $C_n(X)/C_n(A) \to C_{n-1}(X)/C_{n-1}(A)$, giving the quotient chain complex $C_\bullet(X, A) = C_\bullet(X)/C_\bullet(A)$. The *relative homology groups* $H_n(X, A)$, with integer coefficients, are the homology groups of $C_\bullet(X, A)$.

## Construction

The singular simplices of A form a subbasis of those of X, and the alternating boundary preserves their span. The degreewise cokernel is the stated quotient group, and its induced differential is exactly the quotient boundary. Mapping cycles by a map of pairs descends to the homology quotient.

## Depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Chain complexes of abelian groups](../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/chain-complex.md)
- [Homology of a chain complex](../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/homology-group-chain-complex.md)
- [Quotient chain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/quotient-chain-complex.md)

## Proof depends on

- [The short exact singular chain sequence of a pair](singular-chains-and-homology/singular-chain-pair-short-exact.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1, relative singular homology.

## Expansion

- Construct the inclusion-induced singular chain map, verify that its image is the stated singular subcomplex, and identify the induced maps on absolute homology and on the quotient homology groups with the singular homology functors. Preserve the stated integral coefficient convention.

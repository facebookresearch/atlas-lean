# Universal coefficients for singular cohomology

For a space X, an abelian group G and n≥1 there is a natural short exact sequence $0→Ext_Z^1(H_{n-1}(X;Z),G)→H^n(X;G)→Hom_Z(H_n(X;Z),G)→0$. It splits as a sequence of groups, but a splitting is not natural. In degree zero H^0(X;G)≅Hom_Z(H_0(X;Z),G).

## Proof sketch

Apply Hom_Z(-,G) to the free singular chain complex and use the algebraic universal coefficient sequence. The map to Hom is evaluation on homology classes; freeness gives the abstract splitting, while the source’s naturality argument concerns the sequence rather than any chosen splitting.

## Depends on

- [Singular cohomology with coefficients in an abelian group](../singular-cohomology-coefficients.md)
- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.1, Theorem 3.2 and topological form, pp. 195–198.

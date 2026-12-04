# Cellular cochains compute singular cohomology

For a CW complex X and an abelian coefficient group G, the cochain complex with groups $H^n(X^n,X^{n-1};G)$ and the connecting cellular coboundaries computes H^n(X;G). This complex is the dual $Hom_Z(C_n^{cell}(X),G)$ of the integral cellular chain complex.

## Proof sketch

Universal coefficients makes the relative cellular cohomology vanish outside its cell dimension. The exact sequences of the skeleta then identify cohomology with the kernel modulo the image of the adjacent cellular coboundaries. Naturality identifies the coboundary with the dual cellular boundary.

## Depends on

- [The cellular chain complex of a CW complex](../cellular-chain-complex.md)
- [Relative singular cohomology](../relative-cohomology.md)

## Proof depends on

- [Universal coefficients for singular cohomology](universal-coefficient-theorem-cohomology.md)
- [The cohomology long exact sequence of a pair](../singular-cohomology/relative-cochain-sequence/full-native-cohomology-sequence-comparison.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem 3.5 and proof, pp. 202–204.

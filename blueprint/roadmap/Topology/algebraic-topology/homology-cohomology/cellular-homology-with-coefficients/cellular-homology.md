# Cellular chains compute singular homology

For a CW complex $X$ and an abelian group $G$, the homology of the
cellular chain complex $C_*^{\mathrm{cell}}(X;\mathbb Z)\otimes G$ is
$H_*(X;G)$. In degree zero both sides are unreduced. The isomorphisms
are natural for cellular maps.

## Depends on

- [The cellular chain complex](../cellular-chain-complex.md): its differential is the composite of connecting and relative inclusion maps for successive skeleta.
- [Singular homology with coefficients](../singular-homology-functor.md): the comparison is natural in the space.

## Proof depends on

- [The integral pair sequence](../singular-homology/homology-long-exact-sequence-pair.md): it identifies the kernels and images of the cellular differentials in the integral argument.

- [Singular chains with coefficients and the tensor dictionary](coefficient-chain-tensor-dictionary.md)
- [The integral relative simplex generator is a projective-chain equivalence](relative-simplex-integral-generator.md)
- [Relative disk homology with every abelian coefficient group](relative-disk-arbitrary-coefficients.md)
- [Relative homology of consecutive CW skeleta with all coefficients](relative-skeletal-coefficient-groups.md)
- [The same integral cellular boundary matrix acts on every coefficient group](cellular-boundary-coefficient-matrix.md)
- [The cellular kernel/image computation with arbitrary coefficients](finite-skeletal-cellular-comparison.md)
- [The infinite-skeleton cellular comparison](infinite-cellular-coefficient-comparison.md)
- [Naturality of the full cellular comparison](cellular-comparison-naturality.md)

## Expansion

Construct the same lift-and-boundary maps with coefficients in $G$:
the singular chain sequences of the skeletal pairs are split in each
degree before tensoring. Isolate the computation of $H_k(X^n,X^{n-1};G)$ (zero for $k\ne n$, one
copy of $G$ per cell for $k=n$), and prove that the same cellular boundary
matrix acts with coefficients in $G$. Show that singular homology in degree
$n$ is determined by the $(n+1)$-skeleton, using the exact sequences and,
for an infinite CW complex, the fact that a compact subset lies in a
finite subcomplex. The skeletal comparison maps give naturality.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Cellular Homology,” Theorem 2.35, and “Homology with Coefficients”.

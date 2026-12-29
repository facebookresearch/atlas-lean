# The automorphism group of a polarized abelian variety is finite

Let $(A, \lambda)$ be a [polarized](polarization.md) [abelian variety](../abelian-schemes/abelian-scheme.md)
over a field $k$. An automorphism of $(A, \lambda)$ is an automorphism $u$ of the abelian variety $A$
over $k$ with $u^\vee \circ \lambda \circ u = \lambda$, where $u^\vee \colon A^\vee \to A^\vee$ is the
dual homomorphism. The group of automorphisms of $(A, \lambda)$ is finite.

The polarization matters: for an elliptic curve $E$ the group of all automorphisms of $E \times E$
contains $\operatorname{GL}_2(\mathbb{Z})$, which is infinite.

## Depends on

- [Polarization](polarization.md)
- [Dual abelian variety](dual-abelian-variety.md), for $u^\vee$
- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties

## Proof depends on

- [The exponential and the lattice of periods of a complex abelian variety](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md),
  for fields of characteristic zero
- [The Riemann form of an invertible sheaf on a complex abelian variety](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md),
  for the Riemann form of a polarization
- [The Riemann form is positive definite exactly for ample sheaves](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md)
- [The kernel of multiplication by n is finite](isogenies-over-a-field/kernel-of-multiplication-by-n-is-finite.md),
  for the passage from a field of characteristic zero to $\mathbb{C}$ by the torsion points

## Expansion

First compare the statement with the sources below. A good expansion has pages for the finite
generation of $\operatorname{End}(A)$ as an abelian group and for the positivity of the Rosati involution
$x \mapsto x^\dagger$ of $\lambda$; as an automorphism of $(A, \lambda)$ satisfies $u^\dagger u = 1$,
the two give the statement over every field. In characteristic zero the lattice of periods and the
Riemann form of $\lambda$ suffice.

## Sources

- D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in Mathematics 5,
  Oxford University Press, 1970, §21.
- J. S. Milne, "Abelian varieties", in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986, 103–150,
  §17.

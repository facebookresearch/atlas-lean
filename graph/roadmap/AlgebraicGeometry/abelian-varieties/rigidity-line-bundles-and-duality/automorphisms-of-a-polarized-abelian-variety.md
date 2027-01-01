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
- [Positivity of Rosati squares by mixed intersection](positivity-of-rosati-squares-by-mixed-intersection.md)
- [Finite generation of homomorphism groups of abelian varieties](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/finite-generation-of-homomorphism-groups.md), with both varieties equal to $A$.
- [Descent for an integral quadratic height](descent-for-an-integral-quadratic-height.md), for the finiteness of a bounded set of integral endomorphisms.

## Expansion

Check the field and trace conventions against the sources. In positive dimension use $u^\vee\lambda u=\lambda$ to compare the degree polynomials for $u$ and the identity. All polarized automorphisms have the same integral height. The endomorphism group $M$ has a finite generating set, so $M/3M$ is finite. Apply the bounded-set assertion with $b=3$ in every characteristic. Dimension zero gives the trivial group. The complex period argument is an alternative in characteristic zero.

## Sources

- D. Mumford, *Abelian Varieties*, Tata Institute of Fundamental Research Studies in Mathematics 5,
  Oxford University Press, 1970, §21.
- J. S. Milne, "Abelian varieties", in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986, 103–150,
  §17.

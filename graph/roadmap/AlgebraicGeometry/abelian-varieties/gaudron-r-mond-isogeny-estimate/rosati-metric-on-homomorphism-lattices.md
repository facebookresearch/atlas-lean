# Rosati metric on lattices of homomorphisms

Let $A$ and $B$ be abelian varieties over a field $K$ of characteristic zero, with polarizations
$\lambda_A$ and $\lambda_B$ defined over $K$. Write $H=\operatorname{Hom}_K(A,B)$ for the group
of homomorphisms over $K$ and $H_{\mathbb R}=H\otimes_{\mathbb Z}\mathbb R$.

The Rosati metric for these polarizations is given by the Euclidean norm

$$|f|=\sqrt{\operatorname{Tr}_B(f\circ f^\dagger)}\qquad(f\in H_{\mathbb R}).$$

Here $f^\dagger$ denotes the [Rosati adjoint](rosati-form-on-a-product/generalized-rosati-involution.md)
and $\operatorname{Tr}_B$ the [trace](rosati-form-on-a-product/endomorphism-trace.md) on the target
$B$. The image $\Gamma$ of $H$ under $f\mapsto f\otimes 1$ is a full lattice in this Euclidean
space.

Write $\Lambda(\operatorname{Hom}_K(A,B))$ for the
[last minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md)
of $\Gamma$ with this norm, with value $0$ when $H=0$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](rosati-form-on-a-product/endomorphism-trace.md)
- [Generalized Rosati involution](rosati-form-on-a-product/generalized-rosati-involution.md)
- [The Rosati pairing on homomorphisms is an inner product](rosati-pairing-on-homomorphisms.md)
- [Last Minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md)

## Proof depends on

- [The ℓ-adic map on homomorphisms of abelian varieties is injective with torsion-free cokernel](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/l-adic-homomorphisms-and-tate-modules.md), for finite freeness of $H$
- [Identities for the generalized Rosati involution](rosati-form-on-a-product/rosati-identities.md)
- [The Rosati pairing on homomorphisms is an inner product](rosati-pairing-on-homomorphisms.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, p. 2062 (homomorphism groups), Définition 2.6,
  p. 2065, and the opening of p. 2066 (norm and choice of polarizations); §3, pp. 2069–2070
  ([first](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md)
  and last minima in positive rank and the homomorphism lattice).

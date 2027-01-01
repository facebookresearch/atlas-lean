# Faltings's isogeny criterion via rational Tate modules

Let $A$ and $B$ be abelian varieties over a number field $K$. Fix an algebraic closure $\bar K$
of $K$ and any prime $\ell$, and put $G_K = \operatorname{Gal}(\bar K/K)$. Then the following
conditions are equivalent:

1. There is a $K$-isogeny $A \to B$, that is, a finite surjective homomorphism over $K$.
2. There is a $\mathbb Q_\ell$-linear isomorphism $V_\ell A \to V_\ell B$ commuting with the
   actions of $G_K$.

The isomorphism in the second condition is between [rational Tate representations](tate-representations-of-abelian-varieties.md);
it need not identify the specified integral lattices.

## Depends on

- [Abelian schemes](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for isogenies over $K$
- [Tate representations of abelian varieties over number fields](tate-representations-of-abelian-varieties.md)

## Proof depends on

- [Multiplication by an integer factors through an isogeny](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/multiplication-by-n-factors-through-an-isogeny.md), item 2, for an inverse up to multiplication by the degree
- [Faltings's rational Tate isomorphism](faltings-rational-tate-isomorphism.md), to express an equivariant isomorphism as a linear combination of maps induced by $K$-homomorphisms
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), items 2 and 3, for multiplication and torsion counts
- [Rank of the Tate module from torsion counts](../../../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/finite-free-finrank-eq-of-nat-card-torsi.md), to compare dimensions
- [Reduced identity component of a closed subgroup](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/reduced-identity-component-of-a-subgroup.md), applied to the kernel
- [Characterizations of isogenies](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies.md), for the finite-kernel criterion in equal dimensions

## Expansion

Separate the existence of a $K$-homomorphism inducing an invertible map on rational Tate
modules from the criterion that such a homomorphism is an isogeny. Include dimension zero,
with the empty determinant equal to $1$.

## Sources

- [ATLAS, *Faltings's isogeny theorem for abelian varieties*](README.md#sources), item 3, first equivalence.
- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae
  73 (1983), 349–366, Satz 3 and Satz 4 (not read; unverified).
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6,
  Vieweg, 1992, Chapter V (not read; unverified).

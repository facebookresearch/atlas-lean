# A homomorphism from a simple abelian variety with infinite kernel is zero

Let $k$ be an algebraically closed field, $A'$ a simple
[abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $k$, one whose only
[abelian subvarieties](../../../abelian-varieties/quotient-by-an-abelian-subvariety.md) are $0$ and $A'$, and
$\beta \colon A' \to B$ a [homomorphism](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md) to an abelian
variety $B$ over $k$.

1. If the kernel of $\beta$ has infinitely many $k$-points, then $\beta = 0$.
2. In particular, a nonzero endomorphism of $A'$ has finite kernel, so it is surjective and an
   [isogeny](../../../abelian-varieties/isogenies-of-abelian-schemes.md).

Milne uses 1 in the proof of his Lemma I.10.6, and 2 is his remark on the endomorphisms of a simple
abelian variety; for a field that is not perfect, he notes that the geometric reducedness of the
component of the kernel used below needs an argument.

The proof follows the shape of Milne's proof of Lemma 10.6 (*Abelian Varieties*, v2.0, p. 45): a
kernel that is not finite forces the homomorphism to vanish on the simple abelian variety. For 1, let
$G = \ker \beta$, a closed subgroup scheme of $A'$, of finite type over $k$. If $G$ had dimension $0$,
then by the result on schemes of dimension zero it would be affine and a disjoint union of spectra of
local Artinian $k$-algebras, hence a finite disjoint union of one-point spaces, with only finitely
many points; so $\dim G > 0$. As $G$ is equidimensional, the irreducible component of $G$ through $0$
has dimension $\dim G > 0$, and it lies in the connected component $G^0$ through $0$, so
$\dim G^0 > 0$. As $k$ is perfect, the reduced subscheme $(G^0)_{\mathrm{red}}$ is an abelian
subvariety of $A'$ of dimension $\dim G^0 > 0$, so it is $A'$ by simplicity; hence $\beta$ vanishes on
$A'$. For 2, a nonzero endomorphism of $A'$ has finite kernel by 1; its source and target have the
same dimension, so it is surjective and an isogeny.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Quotient of an abelian variety by an abelian subvariety](../../../abelian-varieties/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  homomorphisms
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), for isogenies

## Proof depends on

- [Schemes of finite type over a field of dimension zero are finite](../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/dimension-zero-algebraic-scheme-is-finite.md),
  for the finiteness of a kernel of dimension $0$
- [Group schemes locally of finite type over a field are equidimensional](../../../schemes-and-morphisms/group-schemes-over-a-field/locally-algebraic-group-scheme-is-equidimensional.md),
  for the dimension of the component of the kernel through $0$
- [Irreducible component through the identity](../../../schemes-and-morphisms/group-schemes-over-a-field/exists-unique-minimal-primes-stalk-and-i.md),
  for the unique irreducible component of the kernel through $0$
- [Reduced identity component of a closed subgroup of an abelian variety](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/reduced-identity-component-of-a-subgroup.md),
  for the abelian subvariety $(G^0)_{\mathrm{red}}$ and its dimension
- [Characterizations of isogenies of abelian varieties](../../../abelian-varieties/isogenies-over-a-field/characterizations-of-isogenies.md),
  for 2: equal dimensions and a finite kernel make an isogeny

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §10, the paragraph on an
  endomorphism of a simple abelian variety and its footnote 11, p. 43, and the proof of Lemma 10.6,
  p. 45.
- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, the proof of Lemma 12.2, p. 122.

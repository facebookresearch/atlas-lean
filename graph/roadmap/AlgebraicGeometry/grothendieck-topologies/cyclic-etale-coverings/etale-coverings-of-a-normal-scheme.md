# Finite étale coverings of a normal scheme and its function field

Let $V$ be a connected, locally noetherian, normal scheme with generic point $\eta$ and function
field $K$, let $\Omega$ be an algebraically closed field containing $K$, and let $K^{\mathrm{sep}}$ be
the separable closure of $K$ in $\Omega$; $\Omega$ defines geometric points $a'$ of
$\operatorname{Spec} K$ and $a$ of $V$, and $\pi_1(\operatorname{Spec} K, a') = \operatorname{Gal}(K^{\mathrm{sep}}/K)$.

1. The homomorphism $\pi_1(\operatorname{Spec} K, a') = \operatorname{Gal}(K^{\mathrm{sep}}/K) \to \pi_1(V, a)$
   is surjective, and its kernel is $\operatorname{Gal}(K^{\mathrm{sep}}/K^{\mathrm{un}})$, where
   $K^{\mathrm{un}}$ is the composite of the finite extensions of $K$ in $K^{\mathrm{sep}}$ that are
   unramified over $V$, those in which the normalization of $V$ is étale over $V$.
2. Hence a finite étale covering $Y$ of $V$ is the normalization of $V$ in its generic fibre
   $Y_\eta$, a finite étale $K$-algebra, and a finite étale $K$-algebra is the generic fibre of a
   finite étale covering of $V$ exactly when the normalization of $V$ in it is étale over $V$; a
   connected finite étale covering is the normalization of $V$ in a finite separable field
   extension of $K$.

The inverse image along $\operatorname{Spec} K \to V$ is an exact functor from finite étale
coverings of $V$ to finite étale coverings of $\operatorname{Spec} K$, compatible with the fibre
functors at $a$ and $a'$, and the homomorphism of 1 is the one it induces. By
[The étale fundamental group of the spectrum of a field is its absolute Galois group](../etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/fundamental-group-of-the-spectrum-of-a-field.md),
$\pi_1(\operatorname{Spec} K, a')$ is $\operatorname{Gal}(K^{\mathrm{sep}}/K)$, acting on the fibre
of a finite étale $K$-algebra through its $K$-embeddings into $K^{\mathrm{sep}}$. By
[Surjectivity of the induced map of fundamental groups](../../../CategoryTheory/galois-categories/surjectivity-of-the-induced-map-of-fundamental-groups.md),
the homomorphism is surjective exactly when the generic fibre $Y_\eta$ of every connected finite
étale covering $Y$ of $V$ is connected. Such a $Y$ is integral by
[Étale separated schemes over a normal scheme](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/etale-separated-schemes-over-a-normal-scheme.md),
its item 1, so $Y_\eta$ is the spectrum of its function field and is connected. An element of
$\operatorname{Gal}(K^{\mathrm{sep}}/K)$ maps to the identity of $\pi_1(V, a)$ exactly when it acts
trivially on the fibres of all connected finite étale coverings of $V$, that is, on the
$K$-embeddings into $K^{\mathrm{sep}}$ of their function fields; by
[Connected finite étale coverings of a normal scheme and unramified extensions of its function field](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/connected-etale-coverings-of-a-normal-scheme-and-unramified-extensions.md)
these function fields are, up to isomorphism, the finite extensions of $K$ unramified over $V$,
so the kernel is the subgroup fixing their composite $K^{\mathrm{un}}$.

For 2, a finite étale covering $Y$ of $V$ is flat over $V$, so its generic points are the points
of its generic fibre and its ring of rational functions is the ring of $Y_\eta$; by item 2 of
[Étale separated schemes over a normal scheme](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/etale-separated-schemes-over-a-normal-scheme.md),
$Y$ is isomorphic to the normalization of $V$ in that ring.
So a finite étale $K$-algebra is the generic fibre of a finite étale covering exactly when the
normalization of $V$ in it is finite étale over $V$, which is then that covering, and the
connected case is
[Connected finite étale coverings of a normal scheme and unramified extensions of its function field](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/connected-etale-coverings-of-a-normal-scheme-and-unramified-extensions.md).

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for
  finite étale coverings
- [The étale fundamental group and first étale cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for $\pi_1(V, a)$

## Proof depends on

- [The étale fundamental group of the spectrum of a field is its absolute Galois group](../etale-site-and-fundamental-group/etale-fundamental-group/galois-category-of-finite-etale-coverings/fundamental-group-of-the-spectrum-of-a-field.md),
  for $\pi_1(\operatorname{Spec} K, a')$
- [Surjectivity of the induced map of fundamental groups](../../../CategoryTheory/galois-categories/surjectivity-of-the-induced-map-of-fundamental-groups.md),
  for the surjectivity criterion in 1
- [Étale separated schemes over a normal scheme](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/etale-separated-schemes-over-a-normal-scheme.md),
  for the integrality of connected coverings and for coverings as normalizations
- [Connected finite étale coverings of a normal scheme and unramified extensions of its function field](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/connected-etale-coverings-of-a-normal-scheme-and-unramified-extensions.md),
  for the function fields of connected coverings as the unramified extensions

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé I, Proposition 10.1 and Corollaire 10.2, p. 17, and the proof of 10.2, the definition of
  a finite algebra unramified over the base and Corollaire 10.3, p. 18; Exposé V, Proposition 6.9,
  p. 113; Exposé V, Propositions 8.1 and 8.2 and their proofs, pp. 117–118.
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: §3, "Normal varieties (or schemes)", p. 29.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter III, §9, its first paragraph, p. 113.

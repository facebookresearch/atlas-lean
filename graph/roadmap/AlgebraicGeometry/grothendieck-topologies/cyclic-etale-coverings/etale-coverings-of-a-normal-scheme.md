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

## Expansion

This node is still to be broken down. A good expansion states and links:

- the identification of $\pi_1$ of the spectrum of a field with the Galois group of a separable
  closure (SGA 1, V, Proposition 8.1);
- that the inverse image over $\operatorname{Spec} K$ of a connected finite étale covering of $V$
  is connected, since such a covering is integral (the proof of SGA 1, V, Proposition 8.2, which
  refers to its Exposé I, 10.1), which gives the surjectivity in 1, and the description of the
  kernel through the finite étale coverings, which are the normalizations of $V$ in the unramified
  extensions;
- the passage from 1 to 2 through the classification of finite étale coverings by finite sets with a
  continuous action of $\pi_1$
  ([The étale fundamental group and first étale cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  its item 1); 2 is also stated directly in SGA 1, I: by Proposition 10.1 the connected components of
  a scheme étale and separated over $V$ are integral, with function fields finite and separable over
  $K$; by Corollaire 10.2 such a scheme is finite over $V$ exactly when it is the normalization of
  $V$ in its ring of rational functions; and Corollaire 10.3, with the definition before it of a
  finite $K$-algebra unramified over $V$, makes normalization inverse to the passage to that ring.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for
  finite étale coverings
- [The étale fundamental group and first étale cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for $\pi_1(V, a)$

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé I, Proposition 10.1 and Corollaire 10.2, p. 17, and the proof of 10.2, the definition of
  a finite algebra unramified over the base and Corollaire 10.3, p. 18; Exposé V, Propositions 8.1
  and 8.2 and their proofs, pp. 117–118.
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: §3, "Normal varieties (or schemes)", p. 29.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter III, §9, its first paragraph, p. 113.

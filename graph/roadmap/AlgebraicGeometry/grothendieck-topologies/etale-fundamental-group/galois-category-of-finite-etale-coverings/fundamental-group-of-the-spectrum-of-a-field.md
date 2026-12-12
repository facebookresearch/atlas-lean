# The étale fundamental group of the spectrum of a field is its absolute Galois group

Let $k$ be a field, $\Omega$ an algebraically closed field extension of $k$, defining a geometric
point $a$ of $S = \operatorname{Spec} k$, and $k^{\mathrm{sep}}$ the separable closure of $k$ in
$\Omega$. There is a canonical isomorphism from the topological Galois group
$\operatorname{Gal}(k^{\mathrm{sep}}/k)$ onto the
[étale fundamental group](../../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md)
$\pi_1(S, a)$, the automorphism group of the fibre functor $F_a$ on finite étale coverings of $S$.

A finite étale covering of $S$ is the spectrum of a finite product of finite separable field
extensions of $k$, and its fibre $F_a$ is the set of $k$-homomorphisms from that product to
$\Omega$, which all take values in $k^{\mathrm{sep}}$. An element of
$\operatorname{Gal}(k^{\mathrm{sep}}/k)$ acts on these sets by composition, naturally in the
covering; this is the isomorphism. It is injective since an automorphism of $k^{\mathrm{sep}}$ that
is the identity on every finite separable subextension is the identity, and surjective since the
Galois group acts transitively on the $k$-embeddings of a finite separable extension into
$k^{\mathrm{sep}}$.

## Depends on

- [Arithmetic Fundamental Group](../../../not-yet-classified/etale-fibre-frobenius/arithmetic-fundamental-group.md),
  for $\pi_1(S, a)$ as the automorphism group of the fibre functor
- [Étale morphisms of schemes](../../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  finite étale coverings

## Sources

- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé V, Proposition 8.1 and its proof, p. 117.

# Homomorphisms of abelian varieties are determined by their action on Tate modules

Let $A$ and $B$ be [abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, $k^{\mathrm{sep}}$ a
separable closure of $k$, and $\ell$ a prime different from the characteristic of $k$. Write
$T_\ell A = \varprojlim_n A_{\ell^n}(k^{\mathrm{sep}})$, with multiplication by $\ell$ as transition
maps, and likewise $T_\ell B$; a homomorphism $\alpha \colon A \to B$ induces
$T_\ell \alpha \colon T_\ell A \to T_\ell B$, $(a_n)_n \mapsto (\alpha(a_n))_n$.

1. The map $\operatorname{Hom}(A, B) \to \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$,
   $\alpha \mapsto T_\ell \alpha$, is injective.
2. In particular $\operatorname{Hom}(A, B)$ is torsion-free: if $n \alpha = 0$ for an integer
   $n \ge 1$, then $\alpha = 0$.

For 2, $n \, T_\ell \alpha = 0$ forces $T_\ell \alpha = 0$, as $T_\ell B$ is a free
$\mathbb{Z}_\ell$-module (Milne, Remark I.7.3), and 1 applies.

For 1, let $\bar k$ be an algebraic closure of $k$ containing $k^{\mathrm{sep}}$. The projection
$A_{\bar k} \to A$ is surjective and $\mathcal{O}_A \to \mathcal{O}_A \otimes_k \bar k$ is injective,
so it is an epimorphism in the category of schemes (Grothendieck, SGA 1, VIII 5.1 a)), and
$\alpha \mapsto \alpha_{\bar k}$ is injective. The group scheme $A[\ell^n]$ is étale
([Isogenies of abelian schemes](../../../abelian-varieties/isogenies-and-quotients/isogenies-of-abelian-schemes.md), item 2), so its points over
$\bar k$ are those over $k^{\mathrm{sep}}$, and $T_\ell(\alpha_{\bar k}) = T_\ell \alpha$. We may
therefore assume $k$ algebraically closed. Then there are simple abelian subvarieties
$A_1, \dots, A_r$ of $A$ such that the sum map $A_1 \times \dots \times A_r \to A$ is an isogeny
([Poincaré's complete reducibility theorem](../../../abelian-varieties/heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/complete-reducibility/poincare-reducibility.md),
which holds over any perfect field). If $T_\ell \alpha = 0$, then $\alpha$ kills $A_{\ell^n}(k)$ for every $n$, so the kernel of
its restriction to $A_i$ contains the $\ell^{2 n \dim A_i}$ points of $A_i$ killed by $\ell^n$ for
every $n$ ([Isogenies of abelian schemes](../../../abelian-varieties/isogenies-and-quotients/isogenies-of-abelian-schemes.md), item 3), infinitely many
as $\dim A_i \ge 1$, and that restriction is $0$
([A homomorphism from a simple abelian variety with infinite kernel is zero](homomorphisms-from-simple-abelian-varieties.md)).
So $\alpha$ vanishes on the image of the sum map, which is all of $A(k)$, and $\alpha = 0$ as $A$ is
reduced and its $k$-points are dense.

The ℓ-adic strengthening, the injectivity of
$\operatorname{Hom}(A, B) \otimes \mathbb{Z}_\ell \to \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$
with torsion-free cokernel, is
[The ℓ-adic map on homomorphisms of abelian varieties is injective with torsion-free cokernel](l-adic-homomorphisms-and-tate-modules.md).

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  the commutative group $\operatorname{Hom}(A, B)$
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the groups
  $A_{\ell^n}(k^{\mathrm{sep}})$ of $\ell^n$-torsion points
- [Map Linear Map](../../../../Algebra/not-yet-classified/tate-module/map-linear-map.md), for the
  $\mathbb{Z}_\ell$-linear map $T_\ell \alpha$ of Tate modules

## Proof depends on

- [Poincaré's complete reducibility theorem](../../../abelian-varieties/heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/complete-reducibility/poincare-reducibility.md),
  for the isogeny from a product of simple abelian subvarieties, over the algebraically closed field $k$
- [A homomorphism from a simple abelian variety with infinite kernel is zero](homomorphisms-from-simple-abelian-varieties.md),
  for the vanishing of $\alpha$ on each $A_i$ (its item 1)
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the
  isogenies and the étale group schemes $A[\ell^n]$ (its items 1 and 2), and for the
  $\ell^{2gn}$ points of order dividing $\ell^n$ of an abelian variety of dimension $g$ over
  $k^{\mathrm{sep}}$ (its item 3): with them $T_\ell B$ is free over $\mathbb{Z}_\ell$, and when
  $T_\ell \alpha = 0$ the restriction of $\alpha$ to each $A_i$ of positive dimension has an infinite
  kernel

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 7.3, p. 34; Proposition 10.1, p. 42; the paragraph on an endomorphism of a simple abelian variety, p. 43;
  Lemma 10.6 and its proof, p. 45.
- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, Proposition 12.1 and Lemma 12.2 with its proof, p. 122.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé VIII, Proposition 5.1 a), p. 163.

# Homomorphism groups of abelian varieties are finitely generated

For [abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) $A$ and $B$ over a field $k$, the group
$\operatorname{Hom}(A, B)$ of [homomorphisms](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md) is a finitely
generated abelian group.

Milne proves this in the course of his Theorem I.10.15, and in his 1986 survey through his Lemma
12.7 in the proof of Theorem 12.5. With the torsion-freeness of $\operatorname{Hom}(A, B)$
([Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
item 2), it makes $\operatorname{Hom}(A, B)$ free of finite rank.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the degree: for $\alpha \in \operatorname{End}(A)$, $\deg \alpha$ is the degree of $\alpha$ if
  $\alpha$ is an isogeny and $0$ otherwise, and $\deg$ extends to a homogeneous polynomial function of
  degree $2 \dim A$ on $\operatorname{End}(A) \otimes \mathbb{Q}$ (Milne, Proposition I.10.13, through
  Lemma I.10.12 and intersection numbers; Proposition 12.4 of the 1986 survey);
- for $A$ simple, that a nonzero endomorphism is an isogeny, so that $\deg$ takes positive integer
  values on $\operatorname{End}(A) \smallsetminus \{0\}$; for $e_1, \dots, e_r \in \operatorname{End}(A)$
  linearly independent over $\mathbb{Z}$, this makes $\operatorname{End}(A)$ discrete in
  $\mathbb{Q} e_1 + \dots + \mathbb{Q} e_r$, so that its intersection with that span is finitely
  generated, and, with the divisibility of homomorphisms detected on Tate modules, it makes
  $T_\ell e_1, \dots, T_\ell e_r$ linearly independent over $\mathbb{Z}_\ell$; hence
  $r \le 4 (\dim A)^2$ and $\operatorname{End}(A)$ is finitely generated (Lemma 12.7 of the 1986
  survey and the proof of Theorem 12.5 after it; the proof of Milne's Theorem I.10.15);
- the passage to arbitrary $A$ and $B$ through isogenies with products of simple abelian
  varieties, as $\operatorname{Hom}(A_i, B_j)$ is $0$ or embeds in $\operatorname{End}(A_i)$ for
  simple $A_i$ and $B_j$ (Milne, the end of the proof of Theorem I.10.15), and, over a field that is
  not perfect, the embedding of $\operatorname{Hom}(A, B)$ in $\operatorname{Hom}(A_{\bar k}, B_{\bar k})$
  given by the base change to an algebraic closure.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  the group $\operatorname{Hom}(A, B)$

## Proof depends on

- [Poincaré's complete reducibility theorem](../../../abelian-varieties/heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/complete-reducibility/poincare-reducibility.md),
  for the isogenies with products of simple abelian varieties
- [A homomorphism from a simple abelian variety with infinite kernel is zero](homomorphisms-from-simple-abelian-varieties.md),
  for the nonzero endomorphisms of a simple abelian variety as isogenies (its item 2)
- [Divisibility of a homomorphism of abelian varieties is detected on Tate modules](divisibility-and-tate-modules.md),
  for the linear independence of the $T_\ell e_i$
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the degree of an isogeny
  and the $\ell^{2 g m}$ points of $A$ killed by $\ell^m$ over a separable closure (its item 3)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 10.9, p. 46; Lemma 10.12 and
  Proposition 10.13, p. 47, with the proof of 10.13, p. 48; the proof of Theorem 10.15, pp. 49–50.
- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, Proposition 12.4, p. 123; Lemma 12.7 and the proof of Theorem 12.5, p. 124.

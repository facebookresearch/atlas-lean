# Homomorphism groups of abelian varieties are finitely generated

For [abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) $A$ and $B$ over a field $k$, the group
$\operatorname{Hom}(A, B)$ of [homomorphisms](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md) is a finitely
generated abelian group.

Milne proves this in the course of his Theorem I.10.15, and in his 1986 survey through his Lemma
12.7 in the proof of Theorem 12.5. With the torsion-freeness of $\operatorname{Hom}(A, B)$
([Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
item 2), it makes $\operatorname{Hom}(A, B)$ free of finite rank.

The proof follows the 1986 survey: $\operatorname{Hom}(A, B)$ is a direct summand of $\operatorname{End}(A \times B)$, so it
suffices to treat $\operatorname{End}(A)$; for simple $A$, $\operatorname{End}^0(A)$ is finite-dimensional over $\mathbb{Q}$, as
$\operatorname{End}(A)$ is then finitely generated; this implies that $\operatorname{End}^0(A)$ is finite-dimensional for every
$A$, and $\operatorname{End}(A)$, being torsion-free, is then finitely generated.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  the group $\operatorname{Hom}(A, B)$

## Proof depends on

- [The endomorphism ring of a simple abelian variety is finitely generated](endomorphisms-of-a-simple-abelian-variety-are-finitely-generated.md),
  for $\operatorname{End}^0(A)$ finite-dimensional when $A$ is simple
- [Poincaré's complete reducibility theorem](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/poincare-reducibility.md),
  for the passage from simple $A$ to every $A$
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
  for the torsion-freeness of $\operatorname{End}(A)$ (its item 2)

## Remarks

- the passage to arbitrary $A$ and $B$ through isogenies with products of simple abelian
  varieties, as $\operatorname{Hom}(A_i, B_j)$ is $0$ or embeds in $\operatorname{End}(A_i)$ for
  simple $A_i$ and $B_j$ (Milne, the end of the proof of Theorem I.10.15), and, over a field that is
  not perfect, the embedding of $\operatorname{Hom}(A, B)$ in $\operatorname{Hom}(A_{\bar k}, B_{\bar k})$
  given by the base change to an algebraic closure.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 10.9, p. 46; Lemma 10.12 and
  Proposition 10.13, p. 47, with the proof of 10.13, p. 48; the proof of Theorem 10.15, pp. 49–50.
- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, Proposition 12.4, p. 123; Lemma 12.7 and the proof of Theorem 12.5, p. 124.

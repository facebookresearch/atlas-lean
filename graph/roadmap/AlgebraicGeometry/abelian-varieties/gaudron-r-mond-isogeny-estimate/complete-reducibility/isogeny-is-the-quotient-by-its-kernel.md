# An isogeny is the quotient by its kernel

Let $\alpha \colon A \to B$ be an [isogeny](../is-isogeny.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over a field $k$. Then $\alpha$ identifies $B$ with the quotient of $A$ by the finite subgroup
scheme $\operatorname{Ker}(\alpha)$.

## Remarks

The source's claims beyond the statement above. Milne's course notes use the universal property of
the quotient in Remark I.8.6, where they obtain $\beta$ from the universal property of quotients,
and refer to their Proposition I.8.10, which constructs the quotient of a variety by a finite group
acting on it over an algebraically closed field.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for abelian varieties over $k$
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for the finite flat kernel
  of an isogeny (its item 1)
- [Quotient sheaf of a pre-relation](../../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/quotient-sheaf-of-a-pre-relation.md),
  for the quotient sheaf of $A$ by the action of $\operatorname{Ker}(\alpha)$

## Proof depends on

- [The fibre product of an isogeny with itself](self-fibre-product-of-an-isogeny.md), for the
  isomorphism $\operatorname{Ker}(\alpha) \times_k A \to A \times_B A$ given by
  $(x, a) \mapsto (x + a, a)$
- [A scheme representing a quotient sheaf](../../../grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/representing-a-quotient-sheaf.md),
  with the fppf case in the sentence before it, for $B$ representing $A/\operatorname{Ker}(\alpha)$
- [Isogeny of abelian schemes](../is-isogeny.md), for $\alpha$ flat and surjective
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for $\alpha$ of finite
  presentation and $\operatorname{Ker}(\alpha)$ finite and flat (its item 1)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 8.6, p. 36, which presents
  $B$ as the quotient of $A$ by the subgroup scheme $\operatorname{Ker}(\alpha)$, with a pointer to
  8.10; and Proposition 8.10, p. 38.
- The Stacks Project, <https://stacks.math.columbia.edu/tag/02VE>, read on 13 December 2026:
  Definition 39.20.1 (Tag 02VG) and Lemma 39.20.3 (Tag 03C5), with the sentence before it.
- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*,
  Cambridge University Press, corrected reprint (2022), <https://www.jmilne.org/math/Books/iAG2022.pdf>:
  Definition 5.5, p. 99, and Theorem 5.13 and the paragraph following its proof, p. 101
  (the quotient by the kernel of a faithfully flat homomorphism).

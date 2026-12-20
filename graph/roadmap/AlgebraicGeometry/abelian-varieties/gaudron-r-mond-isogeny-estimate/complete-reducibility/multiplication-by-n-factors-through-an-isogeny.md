# Multiplication by n factors through an isogeny whose kernel it kills

Let $\alpha \colon A \to B$ be an [isogeny](../is-isogeny.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over a field $k$, and for an integer $n \ge 1$ let $n_A \colon A \to A$ be multiplication by $n$
and $A[n] = \operatorname{Ker}(n_A)$.

1. If $\operatorname{Ker}(\alpha) \subset A[n]$, then $n_A$ factors through $\alpha$: there is a
   homomorphism $\beta \colon B \to A$ with $\beta \circ \alpha = n_A$.
2. For $n = \deg(\alpha)$, so that $\operatorname{Ker}(\alpha) \subset A[n]$ by
   [The kernel of an isogeny is killed by its degree](kernel-of-an-isogeny-is-killed-by-its-degree.md),
   $n_A = \beta \circ \alpha$ with $\beta \colon B \to A$ an isogeny.

## Remarks

The source's claims beyond the statement above. J. S. Milne, *Abelian Varieties*, course notes,
version 2.00 (2008), Chapter I, Remark 8.6, p. 36, also states that the degrees of $\alpha$ and
$\beta$ multiply to $n^{2g}$, where $g = \dim A$.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for abelian varieties over $k$
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies and their degree
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md),
  for homomorphisms of abelian varieties
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for $n_A$ and $A[n]$ (its
  item 2)

## Proof depends on

- [An isogeny is the quotient by its kernel](isogeny-is-the-quotient-by-its-kernel.md), for
  $\beta$ in 1
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
  (its item 1; J. S. Milne, *Abelian Varieties*, course notes, Chapter I, Corollary 1.2, p. 9),
  for $\beta$ being a homomorphism, as $\beta(0) = 0$
- [The kernel of an isogeny is killed by its degree](kernel-of-an-isogeny-is-killed-by-its-degree.md),
  for the inclusion in 2
- [Multiplication by n is finite, flat and surjective](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/multiplication-by-n-is-finite-flat-and-surjective.md),
  for $n_A$ as a homomorphism and an isogeny
- [Characterizations of isogenies of abelian varieties](../../rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies.md),
  for Milne's definition of an isogeny, a surjective homomorphism with finite kernel, as a finite,
  flat and surjective one

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 8.6, p. 36.
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §8, the paragraph after Proposition 8.1, p. 12,
  which takes $n = \deg(f)$, observes that $\operatorname{Ker}(f)$ lies in
  $\operatorname{Ker}(n_A)$, and concludes that $n_A = g \circ f$ for an isogeny $g \colon B \to A$.

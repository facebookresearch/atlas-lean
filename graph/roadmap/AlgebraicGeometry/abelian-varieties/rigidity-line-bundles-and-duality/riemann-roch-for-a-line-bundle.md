# Riemann–Roch for a line bundle on an abelian variety

Let $A$ be an abelian variety of dimension $g$ over a field $k$, let $D$ be a Cartier divisor
on $A$ and put $L = \mathcal{O}_A(D)$. Write $(D^g)$ for the top self-intersection number
of $D$ on $A$ (the degree of the cycle $[A]$ when $g = 0$). With $H^r(A,L)$ denoting
Zariski cohomology, the Euler characteristic of $L$ satisfies

$$\chi(L) = \sum_{r \ge 0} (-1)^r \dim_k H^r(A,L) = \frac{(D^g)}{g!}.$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Cartier Line](../../birational-geometry/singularities-of-pairs/pairs-discrepancies-and-multiplier-ideals/log-pairs/cartier-line.md),
  for the Cartier data of $D$ and its associated line bundle
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $L$
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^r(A,L)$
- [Truncated Euler](../../varieties-and-projective-geometry/rational-maps-and-birational-maps/divisor-dynamics/truncated-euler.md), for the Euler characteristic in dimension $g$
- [Intersection numbers of divisors are invariant under linear equivalence](isogenies-over-a-field/self-intersection-of-a-very-ample-divisor-proof/intersection-numbers-under-linear-equivalence.md),
  for the divisor intersection number over an algebraic closure of $k$

## Proof depends on

- [Abelian varieties are projective](abelian-varieties-are-projective.md), for projectivity over $k$
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md),
  for finiteness and flat base change in item 2 and Hirzebruch–Riemann–Roch in item 3
- [Tangent vectors as dual-number points](../../schemes-and-morphisms/group-schemes-and-hopf-algebras/tangent-spaces-of-schemes/tangent-space-equiv-dual-number-points.md)
- [Dimension of the tangent space at a smooth rational point](../../schemes-and-morphisms/group-schemes-and-hopf-algebras/tangent-spaces-of-schemes/rank-tangent-space-of-smooth-of-relative.md)
- [Root bound for a polynomial over an integral domain](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md),
  for uniqueness of the Euler polynomial in item 3

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 11.1(b), p. 54.
- J. S. Milne, *Abelian Varieties*, revised 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: conventions, p. 2; Theorem 4.2(a), p. 6;
  §8, the intersection number before Lemma 8.3, p. 13; Theorem 13.3(b), p. 25.

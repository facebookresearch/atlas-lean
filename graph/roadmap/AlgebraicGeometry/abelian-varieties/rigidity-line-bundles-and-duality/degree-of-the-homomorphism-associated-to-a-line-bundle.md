# Degree of the homomorphism associated to a line bundle

Let $L$ be a line bundle on an abelian variety $A$ over a field $k$. Write $A^\vee$ for the
dual abelian variety and $\varphi_L \colon A \to A^\vee$ for the homomorphism sending a
geometric point $a$ to the class of $t_a^*L \otimes L^{-1}$, where $t_a$ is translation by $a$
and the bundles are taken over the field of the point.

Use the rank of $(\varphi_L)_*\mathcal{O}_A$ as an $\mathcal{O}_{A^\vee}$-module for the degree
when $\varphi_L$ is an isogeny, and set the degree to zero otherwise. With $H^r(A,L)$ denoting
Zariski cohomology, the degree is the square of the Euler characteristic:

$$\deg(\varphi_L) = \chi(L)^2, \qquad \chi(L) = \sum_{r \ge 0} (-1)^r \dim_k H^r(A,L).$$

## Expansion

Separate the comparison of the order of the finite kernel with $\chi(L)^2$ from the vanishing
of $\chi(L)$ for a positive-dimensional kernel. The reduction to an algebraically closed field
also needs compatibility of $\varphi_L$ and its degree with extension of scalars.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $L$
- [Dual abelian variety](dual-abelian-variety.md), for $A^\vee$ and $\varphi_L$
- [Isogeny of abelian schemes](../gaudron-r-mond-isogeny-estimate/is-isogeny.md), for the degree of an isogeny
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^r(A,L)$
- [Truncated Euler](../../varieties-and-projective-geometry/rational-maps-and-birational-maps/divisor-dynamics/truncated-euler.md), for the Euler characteristic

## Proof depends on

- [Dual abelian variety](dual-abelian-variety.md), for equality of the dimensions of $A$ and $A^\vee$
- [Schemes of finite type over a field of dimension zero are finite](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/dimension-zero-algebraic-scheme-is-finite.md),
  for the zero-dimensional kernel case
- [Characterizations of isogenies of abelian varieties](isogenies-over-a-field/characterizations-of-isogenies.md),
  for the finite-kernel criterion in equal dimensions
- [The order of an isogeny kernel equals the degree](../gaudron-r-mond-isogeny-estimate/complete-reducibility/isogeny-kernel-order-equals-degree.md),
  for the scheme-theoretic order of the kernel in the isogeny case
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md),
  for finiteness and flat base change in item 2

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §8, p. 34; the degree convention
  for endomorphisms before Theorem 10.9, p. 46; Theorem 11.1(a), p. 54.
- J. S. Milne, *Abelian Varieties*, revised 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: Theorem 4.2(a), p. 6; Proposition 8.1 and the
  degree definition following its proof, p. 12; §§9–10, pp. 14–17; Theorem 13.3(a), p. 25.

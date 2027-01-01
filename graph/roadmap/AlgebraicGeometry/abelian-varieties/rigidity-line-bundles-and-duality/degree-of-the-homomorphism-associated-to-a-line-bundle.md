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

Check the degree convention against the sources. The universal family identifies $\Lambda(L)$ with the pullback of the normalized Poincaré bundle along $1\times\varphi_L$. This description commutes with field extension. After passage to an algebraic closure, compute $\chi(\Lambda(L))$ in two ways. For a finite kernel, the pullback multiplies the Euler characteristic by the scheme-theoretic order of the kernel. For a positive-dimensional kernel, the map is not dominant and the top intersection vanishes. Compare with the signed square in both cases.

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
- [Euler characteristic of the Mumford bundle](euler-characteristic-of-the-mumford-bundle.md)
- [Euler characteristic of the normalized Poincaré bundle](euler-characteristic-of-the-normalized-poincare-bundle.md)
- [Riemann–Roch for a line bundle on an abelian variety](riemann-roch-for-a-line-bundle.md).
- [Projection formula for intersection numbers](../../birational-geometry/positivity-of-line-bundles/intersection-numbers-of-nef-line-bundles.md), item 5, for arbitrary line bundles, including the case of a drop in dimension.
- The classifying morphism of the Mumford bundle commutes with extension of the field by the universal property of the dual. Kernel dimension is invariant under field extension, and a finite locally free morphism keeps its rank under base change.
- [Fibres over closed points of the image are translates of the kernel after scalar extension](isogenies-over-a-field/characterizations-of-isogenies-proof/fibres-are-translates-of-the-kernel.md).
- [Equidimensional fibres of a homomorphism of abelian varieties](isogenies-over-a-field/characterizations-of-isogenies-proof/equidimensional-fibres-of-a-homomorphism.md), applied at zero to see that a positive-dimensional kernel forces a drop in image dimension.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §8, p. 34; the degree convention
  for endomorphisms before Theorem 10.9, p. 46; Theorem 11.1(a), p. 54.
- J. S. Milne, *Abelian Varieties*, revised 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: Theorem 4.2(a), p. 6; Proposition 8.1 and the
  degree definition following its proof, p. 12; §§9–10, pp. 14–17; Theorem 13.3(a), p. 25.

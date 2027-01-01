# Geometric degrees as integrals of first Chern forms

For a singular subvariety, the proof must establish convergence near the singular locus as
well as the value of the integral. The comparison steps under Expansion remain to be proved.

Let $V$ be a projective complex variety, possibly singular, $Z \subseteq V$ an integral closed
subvariety of dimension $k$, and $\bar L_1, \dots, \bar L_k$ holomorphic line bundles on $V$ with
smooth hermitian metrics, smooth in the sense of local ambient extensions. Then the form $c_1(\bar
L_1) \wedge \dots \wedge c_1(\bar L_k)$ restricted to the regular locus $Z_{\mathrm{reg}}$ is
integrable, and

$$\int_{Z_{\mathrm{reg}}} c_1(\bar L_1) \wedge \dots \wedge c_1(\bar L_k) = \deg\bigl( c_1(L_1) \cdots
c_1(L_k) \mid Z \bigr),$$

the intersection number of the line bundles on $Z$.

Applied to $V = X(\mathbb{C})$ for a projective flat scheme $X$ over $\mathbb{Z}$ (a proper one need
not have projective complex points; it is reduced to this case by a projective modification, Chow's
lemma) and to the complex points of a horizontal cycle, it computes the archimedean term of
Chambert-Loir's recursion for arithmetic degrees only for a **constant** metric on the trivial line
bundle. For $\lVert 1 \rVert = e^{-u}$ with a variable smooth $u$, that term is the weighted
integral $\int_{Z(\mathbb{C})} u\, c_1(\bar L_1) \wedge \dots \wedge c_1(\bar L_k)$ (Chambert-Loir
(2.5.1)), which is not the degree: for $Z = \mathbb{P}^1$, $\bar L_1 = \mathcal{O}(1)$ with
Fubini–Study curvature of total mass $1$ and a nonconstant $u$ of mean zero, it vanishes while the
degree is $1$. A constant $u = t$ gives $t \deg(c_1(L_1) \cdots c_1(L_k) \mid Z)$, which is the
effect of a constant rescaling of a metric on an arithmetic intersection number.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](arithmetic-variety.md), for metrics smooth in
  the sense of local ambient extensions
- [First Chern form of a smooth metric on a complex variety](../adelic-metrics-and-heights/first-chern-form-on-a-complex-variety.md),
  for the local description of smooth forms on a singular space and the curvature convention
  to compare with the real first Chern form
- [Geometric degrees by divisors of sections](../../intersection-theory/geometric-degrees-by-divisors-of-sections.md),
  for the intersection number on the right, including the case $k=0$

## Proof depends on

- [Currents of integration and the support theorems](../../birational-geometry/l2-extension-and-currents/currents-of-integration.md),
  for local finiteness of the volume of the regular locus near the singular locus in an ambient
  manifold
- [Signed measure of a complex cycle and smooth metrized line bundles](../adelic-metrics-and-heights/chern-measure-of-a-complex-cycle.md),
  for the mixed product with the integration current in the algebraic line bundle setting
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md),
  item 2 (GAGA), for comparing holomorphic bundles on the projective variety with algebraic ones
- [Resolution of singularities of quasi-projective varieties](../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md),
  for a projective resolution $\pi\colon\widetilde Z\to Z$ that is an isomorphism over
  $Z_{\mathrm{reg}}$
- [Chern classes via Chern–Weil theory](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/chern-classes-via-chern-weil.md),
  for the de Rham representatives on the smooth resolution
- [Exponential sheaf sequence and the first Chern class](../../hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md),
  items 1 and 2, for the curvature form and divisor class of a holomorphic line bundle
- [Integral cycle class map and Hodge classes](../../hodge-theory/algebraic-cycles-and-lefschetz/integral-cycle-class-map-and-hodge-classes.md),
  for compatibility of intersection and cup products on a smooth projective variety
- [Poincaré–Lelong formula](../../birational-geometry/l2-extension-and-currents/poincare-lelong-formula.md) and its
  [integrated form](../../birational-geometry/l2-extension-and-currents/integrated-poincare-lelong-formula.md), for the
  alternative approach by divisors of sections on a compact complex manifold

## Expansion

1. **Integrability.** Relate the local ambient extensions of the metrics to smooth forms on
   $Z$. Compare integration over $Z_{\mathrm{reg}}$ with the signed measure above, keeping track
   of the factor $(2\pi i)^{-k}$ in its integration current. Prove absolute integrability on
   the regular locus, not just on compact subsets of that locus.
2. **Passage to a resolution.** Compare the integral with the one for the pulled-back metrics
   on $\widetilde Z$, accounting for the exceptional locus. Separately prove invariance of the
   geometric degree under this pullback. The geometric projection formula occurs as item 5 of
   [intersection numbers of nef line bundles](../../birational-geometry/positivity-of-line-bundles/intersection-numbers-of-nef-line-bundles.md);
   it needs a proof independent of the curvature criterion for nefness.
3. **Comparison on the smooth variety.** Match evaluation of the cup product of first Chern
   classes on the fundamental class of $\widetilde Z$ with the degree of the algebraic
   zero-cycle. Alternatively, compare the integrated divisor formula with the geometric
   recursion (2.6.1), including the multiplicities of the divisor and the closed-point case.
   Neither approach should require Poincaré duality on the singular ambient variety $V$.

## Sources

- A. Chambert-Loir, *Arakelov geometry, heights, equidistribution, and the Bogomolov conjecture*,
  Grenoble lecture notes, [arXiv:1904.05630v3](https://arxiv.org/abs/1904.05630v3) (2020),
  §2.3, pp. 2–3 (smoothness); Theorem (2.5), in particular (2.5.1), pp. 3–4 (the weighted
  arithmetic recursion); Remark (2.6), p. 4 (the geometric recursion). Neither recursion
  states the unweighted integral identity above.
- J. I. Burgos Gil, P. Philippon and M. Sombra, *Arithmetic geometry of toric varieties. Metrics,
  measures and heights*, Astérisque 360 (2014), [arXiv:1105.5584v3](https://arxiv.org/abs/1105.5584v3),
  §1.1, pp. 15–17, from the description of smooth forms to the signed measure just before
  Remark 1.1.5 (algebraic line bundles on complex varieties).
- J.-P. Demailly, *Complex Analytic and Differential Geometry*, version of 21 June 2012,
  <https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf>: Chapter III,
  (2.5)–(2.7) (currents of integration on analytic sets), p. 140; Chapter V, Theorem 9.5
  (Chern–Weil), p. 265.
- Provenance: Alpöge's Lean code in the repository leanprover-community/riemann-hypothesis, commit
  79c751e0b0a5ea3bbfc20198c852fa85f28661e6
  (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>),
  whose README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0,
  uses the integrability and the identity, for powers of one line bundle with a smooth metric,
  inside `GlobalTheory.Published.ArDegree`.

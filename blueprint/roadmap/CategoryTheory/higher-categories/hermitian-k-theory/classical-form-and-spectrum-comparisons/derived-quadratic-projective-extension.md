# Extending projective polynomial functors to perfect complexes

For every associative ring $R$, restriction along $\operatorname{Proj}(R)\to\operatorname{Perf}(R)$ induces an equivalence between reduced quadratic functors $\operatorname{Perf}(R)^{\mathrm{op}}\to\mathrm{Sp}$ and reduced degree-two polynomial functors $\operatorname{Proj}(R)^{\mathrm{op}}\to\mathrm{Sp}$, with all natural transformations. In particular a reduced degree-two functor to abelian groups has an essentially unique derived quadratic extension after Eilenberg–MacLane realization.

## Proof sketch

Factor through perfect complexes represented in nonnegative degrees. Right Kan extension followed by the quadratic reflection gives the inverse for the second inclusion; the counit is checked by the explicit $T^{2}$ exact sequence and zero detection by all shifts. For the first inclusion use finite simplicial realization/Dold–Kan presentations of finite projective complexes. Every strongly cocartesian three-cube has a finite presentation by split-injective projective cubes; their degree-two cross-effect decomposition makes the image cube exact.

## Depends on

- [Reduced degree-two functors on projectives](reduced-degree-two-projective-polynomial-functor.md)
- [Perfect complexes over a ring](../../../../RingTheory/algebraic-k-theory/constructions/perfect-complexes-over-a-ring.md)
- [Reduced quadratic functors on a stable category](../quadratic-structures/reduced-quadratic-functor.md)
- [Characterization by bilinear cross effect and exact remainder](../quadratic-structures/quadratic-functor-characterization.md)

## Expansion

1. Build the finite-realization extension using Dold–Kan on nonnegative projective complexes and the localization of finite projective cubes. Identify the degree-two reflection and its unit on projectives, then prove the comparison on the shifts and retracts generating perfect complexes, including the equivalence of natural transformation spaces.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proposition 4.2.18; Lemmas 4.2.33–4.2.37 and complete proof, pp. 71 and 77–80.

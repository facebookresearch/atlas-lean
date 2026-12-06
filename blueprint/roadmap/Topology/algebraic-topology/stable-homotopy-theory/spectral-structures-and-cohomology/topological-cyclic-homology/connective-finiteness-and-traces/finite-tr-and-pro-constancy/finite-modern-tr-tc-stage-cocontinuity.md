# Finite TR and TC stages preserve connective colimits

For p prime and every finite stage r≥1, the modern finite functors TR^r_p and TC^r_p on connective integral cyclotomic spectra preserve colimits after restriction to the selected p-Frobenius. These are the actual stages in C36, with TC^r=fib(R−F) and the initial zero-stage convention.

## Proof sketch

For connective X, the prime-power Tate comparison identifies fib(R:TR^{r+1}→TR^r) with X_{hC_{p^r}}. Start with TR^1=X, whose underlying forgetful functor preserves colimits. Induct using the natural orbit cofiber, then use finite stable fibers to obtain finite TC-stage cocontinuity. This proof is independent of integral TC cocontinuity.

## Depends on

- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [Modern finite TR stages with restriction and Frobenius](modern-finite-tr-restriction-frobenius-stages.md)

## Proof depends on

- [bounded below prime power tate comparison](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/cyclic-prime-power-comparisons/bounded-below-prime-power-tate-comparison.md)
- [relative normal subgroup homotopy orbits](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-orbits.md)
- [finite homotopy orbits preserve connectivity](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/cyclic-prime-power-comparisons/finite-homotopy-orbits-preserve-connectivity.md)
- [stable spectral cofiber fiber comparison](../../genuine-tc-comparisons/stable-spectral-cofiber-fiber-comparison.md)
- [presentable lax equalizer](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/lax-equalizers/presentable-lax-equalizer.md)
- [pointwise functor colimits](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), §2.3, discussion preceding Lemma 2.20, pp. 423–424.

# TC modulo p preserves connective geometric realizations

For a prime p, the functor X↦TC(X)/p from CycSp_{≥0} to Sp preserves geometric realizations.

## Proof sketch

Exactness gives TC(X)/p=TC(X/p). Apply the connectivity bound to the mod-p objects, which are p-complete in this connective range. The mth partial realization agrees with a connective realization below degree m. TC/p is exact and lowers connectivity by at most one, so comparison reduces in each degree to a finite partial realization. Retain the spectral skeletal-connectivity and mod-p completeness inputs.

## Depends on

- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [topological cyclic homology](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)

## Proof depends on

- [TC lowers underlying connectivity by at most one](tc-connectivity-lower-bound.md)
- [Finite skeletal approximation of a connective spectral realization](connective-simplicial-spectral-realization-approximation.md)
- [stable spectral cofiber fiber comparison](../../genuine-tc-comparisons/stable-spectral-cofiber-fiber-comparison.md)
- [presentable lax equalizer](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/lax-equalizers/presentable-lax-equalizer.md)

## Expansion

Compare the Moore quotient with the mod-$p$ operation in spectra and prove its $p$-completeness via nilpotence of multiplication by $p$. Use this separately from the finite skeletal realization argument to reflect the connectivity of the comparison.

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Corollary 2.6, p. 418.

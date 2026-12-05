# Finite modern TC stages recover integral TC modulo p

For a connective integral cyclotomic spectrum X and prime p, the canonical comparison TC(X)/p→lim_{r≥1}(TC^r_p(X)/p) is an equivalence, where the finite modern stages are the homotopy equalizers of restriction and Frobenius on the finite $\mathrm{TR}$ stages.

## Proof sketch

Restrict the integral Frobenius at $p$ while retaining the circle action. Exactness identifies reduction modulo $p$ with evaluation on $X/p$. The latter is $p$-complete and bounded below; the Frobenius targets for primes other than $p$ vanish. Thus the integral fiber formula becomes the single-prime fiber for the circle-action theory. The map from this circle-action fiber to $\operatorname{fib}(1-F:\mathrm{TR}\to\mathrm{TR})$ is a $p$-adic equivalence, by Remark 2.5 and Warning 2.6 of Antieau–Nikolaus; use it modulo $p$. In the inverse limit of the finite equalizers, restriction induces the identity after shifting the tower, and Frobenius induces $F$. Exactness of the finite-stage operations and commutation of mod-$p$ cofibers with spectral limits give the displayed target on the original $X$.

## Depends on

- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [topological cyclic homology](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)
- [Modern finite TR stages with restriction and Frobenius](modern-finite-tr-restriction-frobenius-stages.md)

## Proof depends on

- [bounded below p complete integral p typical tc comparison](../../genuine-tc-comparisons/bounded-below-p-complete-integral-p-typical-tc-comparison.md)
- [mod p quotient commutes with spectral limits](../../completion-and-fixed-point-comparisons/mod-p-quotient-commutes-with-spectral-limits.md)
- [infinity limit](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [pointwise functor colimits](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

Identify the finite recursive tower with the comparison to integral TC after mod-$p$ reduction, respecting the residual actions and the difference map defining the inverse-limit fiber.

## Sources

- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78 — [published article](https://doi.org/10.1090/jams/951), Remark 2.5, Warning 2.6 and Construction 3.18.
- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), §2.3.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), 203–409 — [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Proposition II.1.9 and Lemmas I.2.8–I.2.9.

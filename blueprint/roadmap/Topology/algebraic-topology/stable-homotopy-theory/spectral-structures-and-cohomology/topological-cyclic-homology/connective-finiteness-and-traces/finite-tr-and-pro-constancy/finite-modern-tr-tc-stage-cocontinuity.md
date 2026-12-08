# Finite TR and TC stages preserve connective colimits

Fix a prime $p$ and an integer $r\geq 1$. On $\mathrm{CycSp}_{\geq 0}$ the functors $X\mapsto\mathrm{TR}^r_p(X)$ and $X\mapsto\mathrm{TC}^r_p(X)$ preserve colimits. These are the modern finite stages defined by the finite pullbacks with restriction and Frobenius for the given prime, with $\mathrm{TR}^0_p=0$ and $\mathrm{TC}^r_p=\operatorname{fib}(R-F)$.

## Proof sketch

For connective $X$, Antieau–Nikolaus Remark 2.5 identifies the modern finite pullbacks with the fixed points of the corresponding genuine $p$-typical spectrum. Restriction forgets the highest fixed-point coordinate; Frobenius uses fixed-point restriction, as in the finite-stage construction. Thus the comparison uses the classical $R,F$ at finite stages. Starting with $\mathrm{TR}^1_p(X)=X$, induct using the natural fiber sequence $X_{hC_{p^r}}\to\mathrm{TR}^{r+1}_p(X)\xrightarrow{R}\mathrm{TR}^r_p(X)$ of Clausen–Mathew–Morrow (3); homotopy orbits preserve colimits. In spectra finite fibers commute with colimits, so taking the fiber of $R-F$ yields the claim for $\mathrm{TC}^r_p$.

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

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), §2.1, (3), p. 418, and §2.3, finite-stage discussion before Lemma 2.20, p. 423.
- Benjamin Antieau and Thomas Nikolaus, *Cartier modules and cyclotomic spectra*, J. Amer. Math. Soc. 34 (2021), 1–78 — [published article](https://doi.org/10.1090/jams/951) and [checked version](https://arxiv.org/abs/1809.01714v2), Remark 2.5, pp. 8–9, for the bounded-below genuine comparison; Example 3.4 for Frobenius.

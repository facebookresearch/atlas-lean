# Genuine integral topological cyclic homology

For a genuine integral cyclotomic spectrum $X$, let $X_{(p)}$ be its genuine Prüfer restriction. Define $\mathrm{TC}^{\mathrm{gen}}(X)$ by the pullback with upper-right corner $(UX)^{h\mathbb T}$, lower-left corner $\prod_p\mathrm{TC}^{\mathrm{gen}}(X_{(p)},p)^\wedge_p$, and lower-right corner $\prod_p((UX)^\wedge_p)^{h\mathbb T}$. The right vertical arrow is the product of the maps induced by completion. The bottom arrow is the product of the completed projections from genuine $p$-typical TC for the Prüfer restrictions, followed by the inverse of the $p$-complete circle-to-Prüfer fixed-point equivalence.

## Construction

In the corrected pullback of Nikolaus–Scholze, the $p$th lower component is obtained by applying $p$-completion to the Frobenius-tower projection for $X_{(p)}$. Identify the result using completion of homotopy fixed points and the inverse of circle-to-Prüfer restriction on the completed action:

$$\mathrm{TC}^{\mathrm{gen}}(X_{(p)},p)^\wedge_p\longrightarrow
 ((UX)^{hC_{p^\infty}})^\wedge_p\simeq
 ((UX)^\wedge_p)^{hC_{p^\infty}}\xleftarrow{\ \sim\ }
 ((UX)^\wedge_p)^{h\mathbb T}.$$

## Depends on

- [Genuine integral cyclotomic spectra](../genuine-cyclotomic-models/genuine-integral-cyclotomic-spectrum.md)
- [Genuine p-typical topological cyclic homology](genuine-p-typical-topological-cyclic-homology.md)
- [p-complete objects in a stable category](../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)
- [Homotopy fixed points of a spectrum with group action](../../../stable-structure/homotopy-groups-and-t-structures/homotopy-fixed-points-of-spectrum.md)
- [Prüfer restriction of a genuine integral cyclotomic spectrum](../genuine-cyclotomic-models/genuine-integral-to-p-cyclotomic-prufer-restriction.md)

## Proof depends on

- [Genuine p-typical TC maps to underlying Prüfer fixed points](genuine-p-typical-tc-naive-fixed-point-projection.md)
- [p-completion commutes with homotopy fixed points](../completion-and-fixed-point-comparisons/p-completion-commutes-with-homotopy-fixed-points.md)
- [p-complete circle and Prüfer homotopy fixed points](../../../../../../AlgebraicGeometry/prismatic-and-syntomic-cohomology/syntomic-and-spectral-comparisons/p-complete-circle-prufer-fixed-points.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Diagram (1) and its definition discussion, p. 266; footnote 22 explicitly fixes the corrected convention.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Proposition II.3.4 and proof, p. 259, for the genuine restrictions; proof of Theorem II.4.11, p. 267, identifies the bottom row after the bounded-below comparison.
- Bjørn Ian Dundas, Thomas G. Goodwillie and Randy McCarthy, *The Local Structure of Algebraic K-Theory*, Springer (2013), [published book](https://doi.org/10.1007/978-1-4471-4393-2), Definition 6.4.3.1 and Lemma 6.4.3.2, pp. 261–262, for the original topological Hochschild spectrum construction and the bottom projection.

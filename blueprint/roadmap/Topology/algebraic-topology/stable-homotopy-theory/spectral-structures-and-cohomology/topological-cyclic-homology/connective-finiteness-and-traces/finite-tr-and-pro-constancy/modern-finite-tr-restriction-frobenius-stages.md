# Modern finite TR stages with restriction and Frobenius

For an integral cyclotomic spectrum $X$ and a selected prime $p$, define $\mathrm{TR}^1_p(X)=X$ and recursively

$$\mathrm{TR}^{r+1}_p(X)=X^{hC_{p^r}}\times_{(X^{tC_p})^{hC_{p^{r-1}}}}\mathrm{TR}^r_p(X).$$

The second map is the first-coordinate projection followed by the cyclotomic Frobenius. Retain the residual circle actions and their power reindexing. Restriction drops the first coordinate; Frobenius restricts the fixed-point coordinates and drops the last. These give commuting underlying spectral maps $R,F$. Set $\mathrm{TR}^0=0$ and

$$\mathrm{TC}^r_p(X)=\operatorname{fib}\bigl(R-F:\mathrm{TR}^r_p(X)\to\mathrm{TR}^{r-1}_p(X)\bigr),\qquad \mathrm{TC}^1_p(X)=X.$$

## Proof sketch

Construct the finite pullbacks and their coherent R/F maps from the actual quotient-equivariant Frobenius and canonical fixed-point-to-Tate maps. R/F are underlying spectral maps with their quotient-power transport explicit; no unqualified same-circle equivariance of F is added. This modern model is distinct from the existing genuine-stage constructor; comparisons are separate.

## Depends on

- [cyclotomic spectrum](../../cyclotomic-spectra-and-tc-maps/cyclotomic-spectrum.md)
- [relative normal subgroup tate spectrum](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [relative normal subgroup homotopy fixed points](../../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)
- [infinity limit](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Proof depends on

- [pointwise functor colimits](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

Construct the finite pullbacks with their continuous residual action. Identify the restriction and Frobenius maps and their coherent commuting squares.

## Sources

- Antieau–Nikolaus, Cartier modules and cyclotomic spectra, JAMS34(2021)1–78, DOI10.1090/jams/951 — [source](https://doi.org/10.1090/jams/951), Remark 2.5, Example 3.4 and Construction 3.18.

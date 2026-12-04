# A locally compact factor has the ordinary k-product

In the fixed category $\mathsf{CG}_{\mathcal U}$ on $\mathcal U$-small carriers, let $L$ and $X$ both be $\mathcal U$-compactly generated, and suppose $L$ is locally compact Hausdorff. The categorical k-product $L\times_kX$ has exactly the ordinary product topology $L\times X$. The circle, closed disk and unit interval used in the line-bundle models satisfy these hypotheses.

## Proof sketch

The product-generation theorem applies with both fixed-probe generation hypotheses and the locally compact Hausdorff left factor. It proves that the ordinary product is again an object of CG_U. The ordinary product universal property then supplies the product in this full subcategory, and identifies its topology with the k-product topology. The fixed-universe probe comparison binds the native model to the source category. This is Vogt's locally compact product comparison in the actual fixed domain, with no generation assumption dropped.

## Depends on

- [u compactly generated space](u-compactly-generated-space.md)
- [kified product](kified-product.md)
- [compact hausdorff probe universe comparison](compact-hausdorff-probe-universe-comparison.md)

## Proof depends on

- [u compactly generated space prod of loca](../../not-yet-classified/compactly-generated-product/u-compactly-generated-space-prod-of-loca.md)

## Sources

- R.M.Vogt, Convenient categories of topological spaces for homotopy theory, Archiv der Mathematik22(1971)545–555. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Vogt71.pdf), Proposition3.11 and proof p.552; Theorem5.1(c) and proof p.554, actual compact-Hausdorff-probe specialization.
- Atlas-Lean, implemented compactly generated product theorem at exact source base b77b56030b806df950b442675ea7c5a6070886cf. — [checked source](https://github.com/facebookresearch/atlas-lean/blob/b77b56030b806df950b442675ea7c5a6070886cf/MathlibExt/Topology/Compactness/CompactlyGeneratedProduct.lean), uCompactlyGeneratedSpace_prod_of_locallyCompact_left, lines103–140; both UCompactlyGeneratedSpace hypotheses, LocallyCompactSpace/T2 hypotheses and independent carrier universes retained.

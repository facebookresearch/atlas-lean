# The canonical fixed-points-to-residual-Tate map

For a spectrum $X$ with circle action and a prime $p$, write $X^{h\mathbb T}=\lim_{B\mathbb T}X$. Define

$$\mathrm{can}_p:X^{h\mathbb T}\simeq(X^{hC_p})^{h(\mathbb T/C_p)}\longrightarrow(X^{tC_p})^{h(\mathbb T/C_p)}.$$

The last map is induced by the quotient-equivariant cofiber map from relative fixed points to relative Tate. Transport by $\mathbb T/C_p\simeq\mathbb T$ gives the source's displayed target. The discrete Prufer-action version uses the analogous quotient and iterated limits.

## Construction

Right Kan extension along $B\mathbb T\to B(\mathbb T/C_p)$ followed by the limit over the quotient equals the original limit. Apply the limit functor to the relative norm-cofiber map.

## Depends on

- [Cyclotomic spectra as a lax equalizer](cyclotomic-spectrum.md)
- [p-typical cyclotomic spectra with Prüfer action](p-cyclotomic-spectrum.md)
- [Relative homotopy fixed points of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-homotopy-fixed-points.md)
- [The relative Tate spectrum of a normal finite subgroup](../../../../homotopy-theory/equivariant-homotopy-theory/tate-constructions/relative-normal-subgroup-tate-spectrum.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionII.1.9 p245, formula for can and power-map identification.

# The integral TC fiber formula

For every cyclotomic spectrum $X$, there is a functorial fiber sequence

$$\mathrm{TC}(X)\longrightarrow X^{h\mathbb T}\xrightarrow{(\varphi_p^{h\mathbb T}-\mathrm{can}_p)_p}\prod_{p\text{ prime}}(X^{tC_p})^{h(\mathbb T/C_p)}.$$

This formula is integral and imposes no bounded-below hypothesis. Each target action and map uses the specified quotient power identification.

## Proof sketch

The lax-equalizer mapping-space formula applied from the cyclotomic sphere gives the homotopy equalizer of the Frobenius and canonical maps. Stabilizing the mapping spaces gives the mapping spectrum. In a stable category the equalizer of two maps is the fiber of their difference; retain the product over all primes.

## Depends on

- [Topological cyclic homology from the cyclotomic sphere](topological-cyclic-homology.md)
- [The canonical fixed-points-to-residual-Tate map](residual-tate-can-map.md)
- [The Frobenius map on homotopy fixed points](cyclotomic-frobenius-on-fixed-points.md)

## Proof depends on

- [Mapping spaces in a lax equalizer](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/lax-equalizers/lax-equalizer-mapping-space.md)
- [The mapping spectrum of a stable ∞-category](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionII.1.9(i), pp245–246, full fiber/equalizer proof.

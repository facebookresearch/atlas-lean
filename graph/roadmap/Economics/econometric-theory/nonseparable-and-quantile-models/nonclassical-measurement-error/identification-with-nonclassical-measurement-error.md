# Identification of models with nonclassical measurement error from an instrument

**Theorem.** Under Assumptions 1–5 of the [measurement error model with an instrument](measurement-error-model-with-instrument.md), given the observed density $f_{yx \mid z}$, the equation

$$
f_{yx \mid z}(y, x \mid z) = \int_{\mathcal{X}^*} f_{y \mid x^*}(y \mid x^*)\, f_{x \mid x^*}(x \mid x^*)\, f_{x^* \mid z}(x^* \mid z)\, dx^* \qquad (y \in \mathcal{Y},\ x \in \mathcal{X},\ z \in \mathcal{Z})
$$

has a unique solution $(f_{y \mid x^*}, f_{x \mid x^*}, f_{x^* \mid z})$ among triples of conditional densities that satisfy Assumptions 1–5, where two solutions that differ only on a set of probability zero count as the same. Likewise the equation

$$
f_{yxz}(y, x, z) = \int_{\mathcal{X}^*} f_{yx^*}(y, x^*)\, f_{x \mid x^*}(x \mid x^*)\, f_{z \mid x^*}(z \mid x^*)\, dx^*
$$

has a unique solution $(f_{yx^*}, f_{x \mid x^*}, f_{z \mid x^*})$ in the same sense.

The source proves this in its Appendix along the following route. The first equation follows from the definition of conditional densities and Assumption 2. Writing it for each $y$ as the operator identity $L_{y; x \mid z} = L_{x \mid x^*} \Delta_{y; x^*} L_{x^* \mid z}$ (by Fubini's theorem), integrating over $y$ gives $L_{x \mid z} = L_{x \mid x^*} L_{x^* \mid z}$, so $L_{x^* \mid z} = L_{x \mid x^*}^{-1} L_{x \mid z}$ by injectivity of $L_{x \mid x^*}$, and then

$$
L_{y; x \mid z} L_{x \mid z}^{-1} = L_{x \mid x^*} \Delta_{y; x^*} L_{x \mid x^*}^{-1}
$$

on a dense subset of $G(\mathcal{X})$, using the source's Lemma 1 (under Assumption 1, injectivity of $L_{z \mid x}$ makes $L_{x \mid z}^{-1}$ exist and be densely defined). The left side is determined by observable densities; the right side is a decomposition with eigenvalues $f_{y \mid x^*}(y \mid x^*)$ and eigenfunctions $f_{x \mid x^*}(\cdot \mid x^*)$. Its uniqueness is obtained from the uniqueness of the spectral decomposition of a bounded operator, the unit integral of each eigenfunction (scale), Assumption 4 (eigenfunctions are the same for every $y$, which resolves repeated eigenvalues) and Assumption 5 (indexing by $x^*$). Then $f_{x^* \mid z}$ is identified from $L_{x^* \mid z} = L_{x \mid x^*}^{-1} L_{x \mid z}$, and the second equation follows from $f_{x^*} = \int f_{x^* \mid z} f_z\, dz$, $f_{z \mid x^*} = f_{x^* \mid z} f_z / f_{x^*}$ and $f_{yx^*} = f_{y \mid x^*} f_{x^*}$.

## Depends on

- [Nonclassical measurement error model with an instrument](measurement-error-model-with-instrument.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): the operator form $L_{y; x \mid z} = L_{x \mid x^*} \Delta_{y; x^*} L_{x^* \mid z}$ of the first equation.

## Sources

- Y. Hu and S. M. Schennach, "Instrumental variable treatment of nonclassical measurement error models", *Econometrica* 76(1):195–216, 2008, <https://doi.org/10.1111/j.0012-9682.2008.00823.x>: Section 2, Theorem 1 with equations (5)–(9) and footnote 4; Appendix, the proof of Theorem 1 with equations (12)–(19), footnotes 6–9, and Lemma 1 with its proof.

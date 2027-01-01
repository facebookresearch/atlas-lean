# Mean of the InfoNCE ratio under independent sampling

Let $X,Y_1,\ldots,Y_K$ be mutually independent random variables, where $K\ge 1$, $X$ takes values
in a measurable space $\mathcal X$ and all $Y_j$ have the same law on a measurable space $\mathcal Y$.
For every measurable critic $f:\mathcal X\times\mathcal Y\to\mathbb R$, write

$$
R_j=\frac{\exp f(X,Y_j)}{K^{-1}\sum_{\ell=1}^K\exp f(X,Y_\ell)}\qquad (1\le j\le K).
$$

Then $\mathbb E[R_1]=1$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md) and invariance of the candidate product law under coordinate permutations (`MeasureTheory.Measure.pi_map_piCongrLeft`): swapping $Y_1$ and $Y_j$ with $X$ fixed preserves the joint law and exchanges $R_1$ and $R_j$, so their expectations agree.
- [Integrability of bounded test functions](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integrable-of-bounded.md) for the measurable ratios $0<R_j\le K$.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §2.3, p. 5174, equation (9), with the roles of the variables exchanged to match equation (10).
- [Mathlib, `MeasureTheory.Measure.pi_map_piCongrLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Pi.lean#L748-L752) for reindexing the product law of the candidates.

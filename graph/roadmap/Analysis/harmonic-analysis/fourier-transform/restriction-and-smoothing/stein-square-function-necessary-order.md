# Necessary order for Stein's square function above two

Fix an integer $d\ge 2$ and real numbers $2<p<\infty$ and $\alpha>0$. Suppose there is a finite constant $C>0$ such that every complex Schwartz function $f$ on $\mathbb R^d$ satisfies

$$
\|\mathcal G^\alpha f\|_p\le C\|f\|_p,
$$

where $\mathcal G^\alpha$ is Stein's radius square function and the norms use Lebesgue measure. Then

$$
\alpha>\max\left\{\frac12,\ d\left(\frac12-\frac1p\right)\right\}.
$$

## Depends on

- [Stein's radius square function](stein-radius-square-function.md)
- [Extended norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)

## Proof depends on

- [Radius derivative multiplier](bochner-riesz-radius-derivative.md)
- [Fourier inversion](../fourier-inv-fourier-eq.md) and [the Schwartz transform](../fourier-transform-clm.md), after frequency rescaling
- [Plancherel identity](../../time-frequency-representations/plancherel-inner-product-identity.md)
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Hölder's inequality](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md) on a fixed ball
- [Layer-cake formula for powers](../../../../MeasureTheory/integration/layer-cake-formula/lintegral-rpow-eq-lintegral-meas-le-mul.md)

## Expansion

Separate concentration at a single frequency from concentration along a sphere. For the latter, bound the inverse transforms of thin shells with cancelling radial moments and control sums over many thicknesses. A test at just one thickness would leave equality at the dimension-dependent threshold undecided.

## Sources

- The strict necessity is derived here. For the square function and the earlier report of necessity: Sanghyuk Lee, [*Square function estimates for the Bochner-Riesz means*](https://arxiv.org/abs/1708.01084v3), arXiv:1708.01084v3 (2018), §1, discussion of (4) (not read; unverified).

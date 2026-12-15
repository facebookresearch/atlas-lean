# Pointwise bound of a kernel integral by the row norm

Let $(X,\mathcal A,\mu)$, $(Y,\mathcal B,\nu)$, $N$ and its rows $N_x$ be as on [Almost every row of a square-integrable kernel is square-integrable](rows-of-a-square-integrable-kernel.md): the measures $\mu$ and $\nu$ are [σ-finite](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md), $N:X\times Y\to\mathbb C$ is [measurable](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) for the [product σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md) $\mathcal A\otimes\mathcal B$ with $\int_{X\times Y}|N|^2\,d(\mu\otimes\nu)<\infty$ for the [product measure](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md) $\mu\otimes\nu$, and $N_x(y)=N(x,y)$. Let $f\in L^2(Y,\nu;\mathbb C)$, the [space $L^2$](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) of $\nu$. For every $x\in X$ whose row $N_x$ is square-integrable for $\nu$, and so for [$\mu$-almost every](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $x\in X$, the function $y\mapsto N(x,y)f(y)$ is $\nu$-integrable and

$$\Big|\int_Y N(x,y)f(y)\,d\nu(y)\Big|\le\int_Y|N(x,y)f(y)|\,d\nu(y)\le\|N_x\|_2\,\|f\|_2 ,$$

where $\|N_x\|_2=\big(\int_Y|N(x,y)|^2\,d\nu(y)\big)^{1/2}$, $\|f\|_2=\big(\int_Y|f|^2\,d\nu\big)^{1/2}$, and the integrals are [Lebesgue integrals](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md).

## Depends on

- [Almost every row of a square-integrable kernel is square-integrable](rows-of-a-square-integrable-kernel.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Almost every row of a square-integrable kernel is square-integrable](rows-of-a-square-integrable-kernel.md): the rows are square-integrable for $\mu$-almost every $x$.
- [Measurability of sections of a set](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/sections-measurable.md) and [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md): the row $N_x$, the composite of $N$ with the measurable map $y\mapsto(x,y)$, is measurable.
- [Strongly measurable and measurable functions into a second-countable space](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/strongly-measurable-iff-measurable.md): a strongly measurable representative of $f$, which the definition of $L^2(Y,\nu;\mathbb C)$ provides, is measurable; and the measurable function $y\mapsto N(x,y)f(y)$ is strongly measurable.
- [Pointwise product of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md) and [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): $y\mapsto N(x,y)f(y)$, $|N_x|$ and $|f|$ are measurable.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the case $p=q=2$ for $|N_x|$ and $|f|$ bounds $\int_Y|N(x,y)f(y)|\,d\nu(y)$, taken in $[0,\infty]$, by $\|N_x\|_2\|f\|_2<\infty$, so $y\mapsto N(x,y)f(y)$ is integrable.
- [Integral of a nonnegative integrable function](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): the integral of the integrable real function $y\mapsto|N(x,y)f(y)|$ is its integral in $[0,\infty]$, so the bound of the previous item is the second inequality.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): the first inequality.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), lecture notes, 2018–2019, §1.4, example (3), p. 36 (the Cauchy–Schwarz bound).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), Graduate Studies in Mathematics 157, AMS, 2014, §6.3, (6.12), p. 163, for $X=Y$ and $\mu=\nu$: Cauchy–Schwarz applied to $\int_M|K(x,y)\psi(y)|\,d\mu(y)$ under the integral over $x$.

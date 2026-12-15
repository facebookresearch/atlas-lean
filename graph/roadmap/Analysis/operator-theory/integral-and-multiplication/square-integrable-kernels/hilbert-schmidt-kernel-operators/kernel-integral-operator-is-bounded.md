# The integral operator of a square-integrable kernel is bounded by the kernel norm

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be measure spaces with [σ-finite](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) measures, let $N:X\times Y\to\mathbb C$ be [measurable](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) for the [product σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md) $\mathcal A\otimes\mathcal B$ with

$$\|N\|_2=\Big(\int_{X\times Y}|N|^2\,d(\mu\otimes\nu)\Big)^{1/2}<\infty ,$$

where $\mu\otimes\nu$ is the [product measure](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md) and the integrals are [Lebesgue integrals](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md), and let $K_N$ be its [integral operator](integral-operator-of-a-square-integrable-kernel.md), $K_Nf(x)=\int_Y N(x,y)f(y)\,d\nu(y)$ for [$\mu$-almost every](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $x$. For every $f\in L^2(Y,\nu;\mathbb C)$ the function $K_Nf$ lies in the [space](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) $L^2(X,\mu;\mathbb C)$ and

$$\|K_Nf\|_2\le\|N\|_2\,\|f\|_2 .$$

The map $K_N:L^2(Y,\nu;\mathbb C)\to L^2(X,\mu;\mathbb C)$ is complex-linear, so it is a [bounded operator](../../../bounded-operators/bounded-linear-operator.md) whose operator norm is at most $\|N\|_2$.

## Depends on

- [Integral operator of a square-integrable kernel](integral-operator-of-a-square-integrable-kernel.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Pointwise bound of a kernel integral by the row norm](row-estimate-for-a-kernel-integral.md): $|K_Nf(x)|\le\|N_x\|_2\|f\|_2$ for $\mu$-almost every $x$, and $y\mapsto N(x,y)f(y)$ is $\nu$-integrable for those $x$.
- [Strongly measurable and measurable functions into a second-countable space](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/strongly-measurable-iff-measurable.md): a strongly measurable representative of $f$, which the definition of $L^2(Y,\nu;\mathbb C)$ provides, is measurable; and the measurable function $(x,y)\mapsto N(x,y)f(y)$ is strongly measurable.
- [Composition of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md) and [Pointwise product of measurable maps](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md): $(x,y)\mapsto f(y)$, the composite of $f$ with the second projection, which is measurable for $\mathcal A\otimes\mathcal B$ by its definition, and $(x,y)\mapsto N(x,y)f(y)$ are measurable.
- [Measurability of a partial Bochner integral](../../../../../MeasureTheory/integration/iterated-integrals/integral-prod-right-measurable.md): applied to $(x,y)\mapsto N(x,y)f(y)$, it makes $x\mapsto\int_Y N(x,y)f(y)\,d\nu(y)$, a representative of $K_Nf$, strongly measurable.
- [Monotonicity of the integral almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): integrating the square of the first item's bound gives $\int_X|K_Nf|^2\,d\mu\le\int_X\|f\|_2^2\,\|N_x\|_2^2\,d\mu(x)$ in $[0,\infty]$.
- [Additivity and positive homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md): $\int_X\|f\|_2^2\,\|N_x\|_2^2\,d\mu(x)=\|f\|_2^2\int_X\|N_x\|_2^2\,d\mu(x)$, for the constant $\|f\|_2^2<\infty$ and the measurable function $x\mapsto\|N_x\|_2^2$.
- [Almost every row of a square-integrable kernel is square-integrable](rows-of-a-square-integrable-kernel.md): $\int_X\|N_x\|_2^2\,d\mu(x)=\|N\|_2^2$.
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md) and [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): linearity in $f$, row by row, at the $x$ of the first item.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), lecture notes, 2018–2019, §1.4, example (3), p. 36 (the bound, linearity and continuity, for two σ-finite measure spaces).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), Graduate Studies in Mathematics 157, AMS, 2014, §6.3, (6.12), p. 163: the same bound for $X=Y$ and $\mu=\nu$.

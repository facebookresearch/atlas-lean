# Integral operator of a square-integrable kernel

Let $(X,\mathcal A,\mu)$ and $(Y,\mathcal B,\nu)$ be measure spaces with [σ-finite](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md) measures, and let $N:X\times Y\to\mathbb C$ be [measurable](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) for the [product σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md) $\mathcal A\otimes\mathcal B$ with $\int_{X\times Y}|N|^2\,d(\mu\otimes\nu)<\infty$, where $\mu\otimes\nu$ is the [product measure](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md) and the integrals here are [Lebesgue integrals](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md). For $f$ in the [space $L^2(Y,\nu;\mathbb C)$](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), the function $K_Nf$ is defined at [$\mu$-almost every](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) $x\in X$ by

$$K_Nf(x)=\int_Y N(x,y)\,f(y)\,d\nu(y):$$

by [Pointwise bound of a kernel integral by the row norm](row-estimate-for-a-kernel-integral.md), the integrand is $\nu$-integrable for $\mu$-almost every $x$, and $K_Nf$ is the function so defined almost everywhere on $X$, taken up to $\mu$-null sets. The map $K_N:f\mapsto K_Nf$ is the integral operator of kernel $N$, also called the kernel operator of Hilbert–Schmidt type with kernel $N$.

## Remarks

The source's claims beyond the statement above. On p. 36 the source also claims what [The integral operator of a square-integrable kernel is bounded by the kernel norm](kernel-integral-operator-is-bounded.md) and [The integral operator of a square-integrable kernel is compact](kernel-integral-operator-is-compact.md) state.

## Depends on

- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Product measure by vertical sections](../../../../../MeasureTheory/integration/iterated-integrals/product-measure-vertical.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Pointwise bound of a kernel integral by the row norm](row-estimate-for-a-kernel-integral.md)

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), lecture notes, 2018–2019, §1.4, example (3), p. 36 (the definition, for two σ-finite measure spaces).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=175), Graduate Studies in Mathematics 157, AMS, 2014, §6.3, (6.11), p. 163: the same operator for $X=Y$ and $\mu=\nu$, there called a Hilbert–Schmidt operator.
- Paul Garrett, [*Operators on Hilbert spaces*](https://www-users.cse.umn.edu/~garrett/m/real/notes_2016-17/08a-ops_on_Hsp.pdf), lecture notes, 24 February 2017, §6.1, p. 6: for $K\in L^2(X\times Y)$ the operator there maps $L^2(X)$ to $L^2(Y)$ and integrates over the first variable, the transpose of the convention above.

# Rectangle tests for a positivity-preserving integral operator

Let $n\ge1$ and let $T$ be a bounded operator on complex $L^2(\mathbb R^n)$. Assume it is represented on bounded compactly supported inputs by a locally integrable kernel $K(x,y)$: for each such $f$, $(Tf)(x)=\int K(x,y)f(y)\,dy$ almost everywhere. Then the following are equivalent:

1. $T$ sends each almost everywhere nonnegative function to an almost everywhere nonnegative function.
2. $\int_{E\times F}K(x,y)\,dx\,dy$ is real and nonnegative for every pair of bounded measurable sets $E,F$.
3. $K$ is real and nonnegative almost everywhere for product Lebesgue measure.

This applies in particular to square-integrable kernels. Positivity here means preserving the pointwise order, not positivity of the quadratic form. Zeros of the kernel, even on sets of positive product measure, are allowed.

## Depends on

- [Preserving and improving positivity in $L^2$](../../positivity-and-schr-dinger-ground-states/preserving-and-improving-positivity-in-l2.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input and output are classes modulo Lebesgue null sets; nonnegative means represented by a real function with values in the closed nonnegative ray almost everywhere.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)

## Expansion

A good expansion links:

- the implication from (1) to (2), by applying $T$ to indicators of bounded sets;
- the implication from (2) to (3), by the Lebesgue differentiation theorem along products of cubes;
- the implication from (3) to (1), by truncating a nonnegative input and passing to an $L^2$ limit;
- the fact that a square-integrable kernel defines a bounded operator on $L^2(\mathbb R^n)$ with norm at most $\|K\|_{L^2}$, represented by its kernel on bounded compactly supported inputs;
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md);
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md);
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=286), AMS Graduate Studies in Mathematics 157 (2014), §10.5, printed p. 272, for the definition of a positivity-preserving operator.



- Teschl, §10.5, Problem 10.12, printed p. 274, poses the equivalence of positivity preservation and kernel nonnegativity for bounded integral operators on $L^2(ℝ^n)$. The hint uses density of rectangular indicators (Problem 0.41, p. 38).

The rectangle test and the extension in the locally integrable setting are derived here.

# Rectangle tests for a positivity-preserving integral operator

Let $n\ge1$ and let $T$ be a bounded operator on complex $L^2(\mathbb R^n)$. Assume it is represented on bounded compactly supported inputs by a locally integrable kernel $K(x,y)$: for each such $f$, $(Tf)(x)=\int K(x,y)f(y)\,dy$ almost everywhere. Then the following are equivalent:

1. $T$ sends each almost everywhere nonnegative function to an almost everywhere nonnegative function.
2. $\int_{E\times F}K(x,y)\,dx\,dy$ is real and nonnegative for every pair of bounded measurable sets $E,F$.
3. $K$ is real and nonnegative almost everywhere for product Lebesgue measure.

This applies in particular to square-integrable kernels. Positivity here means preserving the pointwise order, not positivity of the quadratic form. Zeros of the kernel, even on sets of positive product measure, are allowed.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input and output are classes modulo Lebesgue null sets; nonnegative means represented by a real function with values in the closed nonnegative ray almost everywhere.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): test with the indicator of $F$ and integrate its image over $E$. Local integrability makes the integral of $|K|$ on this bounded rectangle finite, so Fubini identifies the result with the rectangle integral. If $T$ preserves nonnegativity, the result is real and nonnegative.
- [Lebesgue differentiation theorem for doubling measures](../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): use the maximum norm on $\mathbb R^{2n}$. Each ball there is a product of two equal-radius cubes in $\mathbb R^n$, hence has a real nonnegative average of $K$ by the rectangle test. Lebesgue measure is doubling for this metric (doubling the radius multiplies volume by $2^{2n}$). The averages on shrinking cubes tend to $K(x,y)$ at product-almost every point; the closed nonnegative ray contains their limit.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md): if $K\ge0$ almost everywhere, Fubini on an exhaustion by boxes gives nonnegative rows for almost every $x$. The kernel formula therefore gives $Tf_m\ge0$ for $f_m=1_{[-m,m]^n}\min(f,m)$ whenever $f\ge0$ lies in $L^2$. As $f_m\to f$ in $L^2$ by dominated convergence, boundedness gives $Tf_m\to Tf$ there. The distance of a complex number to the closed nonnegative ray is at most its distance to any point in that ray. Its $L^2$ norm for $Tf$ is thus at most $\|Tf-Tf_m\|_2$ for every $m$, proving $Tf\ge0$ almost everywhere.
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): a product-square-integrable kernel is locally integrable by Cauchy–Schwarz on bounded boxes and induces a bounded operator with the required representation. No compactness hypothesis is needed in the rectangle argument.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=286), AMS Graduate Studies in Mathematics 157 (2014), §10.5. The kernel characterization is posed as an exercise in Problem 10.12, printed p. 274. The definition of positivity preserving and its pairing test are on p. 272; the exercise points to the rectangle indicators of Problem 0.41, p. 38. The locally integrable representation above specifies when the rectangle tests are ordinary integrals.

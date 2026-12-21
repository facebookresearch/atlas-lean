# L¹ ∩ L² agreement for the Fourier transform in arbitrary dimension

Let $n$ be a positive integer. Let $f$ belong to [$L^1(\mathbb R^n)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) $\cap$ [$L^2(\mathbb R^n)$](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), with complex values. Let $\mathcal S(\mathbb R^n)$ denote the [Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md) and let $\mathcal F:\mathcal S(\mathbb R^n)\to\mathcal S(\mathbb R^n)$ denote the Fourier transform defined, for $g\in\mathcal S(\mathbb R^n)$ and $p\in\mathbb R^n$, by

$$
\widehat g(p)=\frac{1}{(2\pi)^{n/2}}\int_{\mathbb R^n}e^{-ip\cdot x}g(x)\,dx,
$$

with $p\cdot x$ the Euclidean inner product and $dx$ Lebesgue measure. Let $\mathcal F:L^2(\mathbb R^n)\to L^2(\mathbb R^n)$ denote its unitary extension to $L^2$. Then $\mathcal F(f)$ agrees [almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) with the [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

$$
p\mapsto \frac{1}{(2\pi)^{n/2}}\int_{\mathbb R^n}e^{-ip\cdot x}f(x)\,dx,
$$

for $p\in\mathbb R^n$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Schwartz space](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [$L^p$ membership under truncation to a set](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/indicators-in-lp-spaces/lp-membership-under-truncation-to-a-set.md), for $f\chi_{B_m(0)}$ in both spaces.
- [$L^p$ convergence through representatives](../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/lp-convergence-through-representatives.md), for convergence of the truncations in $L^1$ and $L^2$.
- [Dominated convergence theorem for nonnegative functions](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md), for the first and second powers of the truncation error.
- [Comparison of $L^p$ seminorms for $p \le q$](../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md), for the continuous inclusion $L^2(X)\subseteq L^1(X)$ on bounded measurable sets $X$.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md), for $L^2$ approximation with restricted Lebesgue measure.

## Expansion

- Simultaneous $L^1$ and $L^2$ approximation by smooth compactly supported functions, with support control for each ball truncation.
- Almost-everywhere agreement of the two Fourier limits in the normalization $(2\pi)^{-n/2}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS, Graduate Studies in Mathematics 157, §7.1, Lemma 7.6 and (7.12), p.190.

## Related topics

- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../../harmonic-analysis/fourier-transform/the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md)
- [Classical derivatives from integrable Fourier moments](classical-derivatives-from-integrable-fourier-moments.md)

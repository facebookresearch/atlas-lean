# Width threshold for Cauchy kernel deconvolution

For $h>0$ let $P_h(x)=h/[\pi(x^2+h^2)]$ on $\mathbb R$. Given widths $a,b>0$, consider the convolution equation

$$
\int_{\mathbb R}P_a(x-y)\,d\nu(y)=P_b(x)\qquad(x\in\mathbb R)
$$

for a finite complex Borel measure $\nu$. If $b>a$, its unique solution has density $P_{b-a}$. If $b=a$, the unique solution is the unit point mass $\delta_0$. If $b<a$, there is no such measure. Thus, identifying an input $u\in L^1(\mathbb R)$ with the measure $u(y)\,dy$, an $L^1$ input exists exactly when $b>a$. As $b\downarrow a$ from above, the solution measures converge to $\delta_0$ against every bounded continuous test function; their densities do not converge in $L^1$.

In particular the unnormalized equation

$$
\int_{\mathbb R}\frac{u(x-y)}{1+y^2}\,dy=\frac{1}{4+x^2}
$$

has the unique $L^1(\mathbb R)$ solution $u(x)=1/[2\pi(1+x^2)]$, up to equality almost everywhere.

## Depends on

- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md)
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): the integrals $\int P_a(x-y)\,d\nu(y)$ against $\nu$; the transform of $\nu$ is $\widehat\nu(\xi)=\int e^{-i\xi y}\,d\nu(y)$, and measures $\nu_n$ converge to $\nu$ against every bounded continuous test function when $I_{\nu_n}(\varphi)\to I_\nu(\varphi)$ for each bounded continuous $\varphi$.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Poisson smoothing of a finite complex Borel measure on the line and its Fourier transform](poisson-smoothing-of-a-finite-complex-measure-on-the-line.md): the equation becomes $e^{-a|\xi|}\widehat\nu(\xi)=e^{-b|\xi|}$, and for $b>a$, $P_a*P_{b-a}=P_b$ by comparing transforms.
- [Fourier integral of the reciprocal quadratic](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/semicircle-estimate-and-cauchy-fourier-integral/fourier-integral-of-the-reciprocal-quadratic.md): the transform $e^{-h|\xi|}$ of $P_h$ and $\int P_h=1$.
- [Fourier transforms determine finite complex Borel measures on the real line](../../../../MeasureTheory/signed-vector-measures/complex-measures/fourier-transforms-determine-finite-complex-measures-on-the-line.md): a finite complex measure is determined by its transform.
- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md): $|\widehat\nu(\xi)|\le|\nu|(\mathbb R)$, which rules out $b<a$.
- [Integral against a scalar point-mass measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): $\widehat{\delta_0}=1$ and $\int P_a(x-y)\,d\delta_0(y)=P_a(x)$.
- [The complex integral through the Jordan parts of the real and imaginary parts](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-through-jordan-parts.md): the measure $P_{b-a}(y)\,dy$ has the integrals $\int fP_{b-a}\,dy$.
- [Uniqueness of the Jordan decomposition](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-injective.md): the Jordan decomposition of the positive measure $P_{b-a}(y)\,dy$ is $(P_{b-a}\,dy,0)$.
- [Fourier inversion formula](../fourier-inv-fourier-eq.md): continuous integrable functions with the same integrable transform are equal.
- [Cauchy–Poisson kernels concentrate at the origin against bounded continuous functions but have no L¹ limit](cauchy-poisson-kernels-concentrate-weakly-without-an-l1-limit.md): the measures $P_{b-a}(y)\,dy$ converge to $\delta_0$ against every bounded continuous test function as $b\downarrow a$, while the densities $P_{b-a}$ have no $L^1$ limit.
- [Agreement almost everywhere from finite-mass tests](../../../../MeasureTheory/integration/bochner-integration-and-integrability/equal-set-integrals-determine-an-integrable-func/agreement-almost-everywhere-from-finite-mass-tes.md): two integrable densities of the same measure agree almost everywhere.
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): integrals against $P_{b-a}(y)\,dy$ and $u(y)\,dy$ are integrals of $fP_{b-a}$ and $fu$, through the positive and negative parts.
- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the reflection $y\mapsto x-y$ in the unnormalized equation.
- [Lebesgue measure of a closed interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): at $[0,0]$: the singleton $\{0\}$ is Lebesgue-null, so no measure $u(y)\,dy$ equals $\delta_0$.
- [Translation invariance of Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md): the substitution $z=x-y$ in the unnormalized equation.

## Expansion

- Check the Poisson kernel and its Fourier multiplier against [Victor Ivrii, *Partial Differential Equations* (§5.3.3, (5.3.18)–(5.3.19), p. 200)][ivrii2021pde], and the special case against Problem 10(e) to §5.3, printed p. 208.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.3, (5.3.18)–(5.3.19), printed p. 200, for the Poisson kernel on the line and its Fourier multiplier. Problems to §5.3, Problem 10(e), printed p. 208, poses the special case, inverting convolution by $1/(1+x^2)$ on the target $1/(4+x^2)$, as an exercise.

The main result is derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218

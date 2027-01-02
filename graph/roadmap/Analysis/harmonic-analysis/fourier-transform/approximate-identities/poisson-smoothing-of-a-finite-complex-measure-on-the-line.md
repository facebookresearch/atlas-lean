# Poisson smoothing of a finite complex Borel measure on the line and its Fourier transform

For $h>0$ let $P_h(x)=h/[\pi(x^2+h^2)]$ on $\mathbb R$. Let $\nu$ be a complex measure on the Borel sets of $\mathbb R$. For a complex measure $\nu$ and a bounded measurable $f$, $I_\nu(f)=\int f\,d\nu$ is the integral pairing of the linked page. Put

$$
g(x)=I_\nu\bigl(P_h(x-\cdot)\bigr)=\int_{\mathbb R}P_h(x-y)\,d\nu(y)\qquad(x\in\mathbb R).
$$

Then $g$ is continuous, $|g(x)|\le|\nu|(\mathbb R)/(\pi h)$ for every $x$, $g$ is Lebesgue integrable, and for every real $\xi$

$$
\int_{\mathbb R}e^{-i\xi x}g(x)\,dx=e^{-h|\xi|}\,I_\nu(e_\xi),\qquad e_\xi(y)=e^{-i\xi y} .
$$

## Depends on

- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)
- [Finite total variation of a complex measure](../../../../MeasureTheory/signed-vector-measures/regular-total-variation-of-vector-signed-and-com/is-finite-measure-variation-2.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The complex integral through the Jordan parts of the real and imaginary parts](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-through-jordan-parts.md): writes $g$ and $I_\nu(e_\xi)$ through four finite positive measures.
- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md): $|g(x)|\le\sup P_h\cdot|\nu|(\mathbb R)$ with $\sup P_h=1/(\pi h)$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of $g$, with the constant majorant $1/(\pi h)$ against each finite measure.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): $\int\int P_h(x-y)\,dx\,d\mu(y)=\mu(\mathbb R)<\infty$ for each of the four measures $\mu$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanges the $x$ and $y$ integrals of $e^{-i\xi x}P_h(x-y)$.
- [Translation invariance of Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md): the substitution $x=y+z$.
- [Fourier integral of the reciprocal quadratic](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/semicircle-estimate-and-cauchy-fourier-integral/fourier-integral-of-the-reciprocal-quadratic.md): at $s=-\xi$, divided by $\pi/h$: $\int e^{-i\xi z}P_h(z)\,dz=e^{-h|\xi|}$, and $\int P_h=1$ at $\xi=0$.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): recombines the four terms.
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): the coefficients $\pm1$, $\pm i$.
- [Borel σ-algebra of a countable product of second-countable spaces](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md): in its two-factor case, the Borel sets of $\mathbb R^2$ are the product $\sigma$-algebra, so the continuous kernel $(x,y)\mapsto P_h(x-y)$ is product-measurable for Tonelli and Fubini.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.

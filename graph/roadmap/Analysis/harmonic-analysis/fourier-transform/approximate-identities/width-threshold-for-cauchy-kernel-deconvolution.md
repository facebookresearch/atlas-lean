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

## Proof depends on

- [Fourier inversion formula](../fourier-inv-fourier-eq.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Expansion

A good expansion links:

- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md), for the integrals against $\nu$.
- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md), for the bound $|\widehat\nu(\xi)|\le|\nu|(\mathbb R)$.
- [Integral against a scalar point-mass measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md), for the case $b=a$.
- A page for the polar decomposition $d\nu=\theta\,d|\nu|$, with $|\theta|=1$, of a finite complex measure.
- A page for the Fourier transform $\widehat\nu(\xi)=\int e^{-i\xi y}\,d\nu(y)$ of a finite complex Borel measure on $\mathbb R$.
- A page for the Poisson kernel $P_h$ on $\mathbb R$ and its Fourier transform $\widehat{P_h}(\xi)=e^{-h|\xi|}$ (Ivrii, §5.3.3, (5.3.18)–(5.3.19), printed p. 200).
- A page for the convolution $P_h*\nu$ of the Poisson kernel with a finite complex measure and its transform $\widehat{P_h*\nu}=e^{-h|\xi|}\,\widehat\nu$.
- A page for convergence of finite measures against every bounded continuous test function.
- A page stating that a finite complex Borel measure on $\mathbb R$ is determined by its integrals of bounded continuous functions.
- A page stating that a finite complex Borel measure on $\mathbb R$ is determined by its Fourier transform.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.3, (5.3.18)–(5.3.19), printed p. 200, for the Poisson kernel on the line and its Fourier multiplier. Problems to §5.3, Problem 10(e), printed p. 208, poses the special case, inverting convolution by $1/(1+x^2)$ on the target $1/(4+x^2)$, as an exercise.

The main result is derived here.

# How far a Gaussian heat profile can be continued back to a finite measure

For $s>0$ write $H_s(x)=(4\pi s)^{-1/2}e^{-x^2/(4s)}$ for the mass-one heat kernel on the line, the fundamental solution of $u_t=u_{xx}$ at time $s$. For a finite complex Borel measure $\eta$ on $\mathbb R$, write $(H_t*\eta)(x)=\int_{\mathbb R}H_t(x-y)\,d\eta(y)$. Fix $t,\tau>0$, $m\in\mathbb R$ and a nonzero complex amplitude $c$. Among all finite complex Borel measures $\eta$, the backward problem

$$
(H_t*\eta)(x)=cH_\tau(x-m)
$$

has the following complete classification:

- If $t<\tau$, the only initial measure has density $cH_{\tau-t}(x-m)$.
- If $t=\tau$, the only initial measure is $c\delta_m$; no $L^1$ density works.
- If $t>\tau$, no finite measure works, even if sign changes are permitted.

In particular the unique integrable solution of Ivrii’s equation

$$
e^{-x^2/2}=\frac1{\sqrt{6\pi}}\int_{\mathbb R}e^{-2(x-y)^2}u(y)\,dy
$$

is $u(y)=4e^{-2y^2/3}$ up to equality almost everywhere.

## Depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Integral pairing of a bounded measurable function and complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)

## Proof depends on

- [Char Fun eq of is Gaussian](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md): the Fourier transform of a Gaussian.
- [Characteristic function of a measure](../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md): the Fourier transform of a finite measure.
- [Heat Solution semigroup of exp growth](heat-solution-semigroup-of-exp-growth.md): heat kernels compose by adding times.

## Expansion

A good expansion links:

- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for the Gaussian integrals behind the semigroup identity and the transforms.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md), for exchanging integrals against $dx$ and $|\eta|$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for continuity of $H_t*\eta$ and the limits in the uniqueness argument.
- [Total-variation norm bound for a bounded complex integral](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/norm-complex-integral-le.md), for the bound $|\widehat\eta(\xi)|\le|\eta|(\mathbb R)$.
- [Jordan decomposition of a finite signed measure](../../../../MeasureTheory/signed-vector-measures/jordan-decomposition-of-signed-measures/to-signed-measure-to-jordan-decomposition.md) and [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), for identifying a measure from its values on open intervals.
- A page for the polar decomposition $d\eta=h\,d|\eta|$, with $|h|=1$, of a finite complex measure.
- A page stating that $H_\varepsilon*\varphi\to\varphi$ uniformly as $\varepsilon\downarrow0$ for every compactly supported continuous $\varphi$.
- A page stating that a finite complex Borel measure on $\mathbb R$ is determined by its integrals of compactly supported continuous functions.
- A page stating that a finite complex Borel measure on $\mathbb R$ is determined by its Fourier transform $\widehat\eta(\xi)=\int e^{-iy\xi}\,d\eta(y)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The equation in the last clause is posed, without an answer, in the Problems to §5.3, Problem 10(d), printed p. 208. The main result is derived here.

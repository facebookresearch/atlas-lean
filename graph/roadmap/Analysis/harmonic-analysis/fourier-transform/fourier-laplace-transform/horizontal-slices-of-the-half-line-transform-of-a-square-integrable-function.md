# Horizontal slices of the half-line transform of a square-integrable function

Let $u\in L^2(\mathbb R)$ vanish almost everywhere on $(-\infty,0)$. For $\operatorname{Im}z<0$ the integral

$$
F(z)=\frac1{\sqrt{2\pi}}\int_0^\infty u(x)e^{-ixz}\,dx
$$

converges absolutely, and $F$ is holomorphic on the open lower half-plane. For $\eta>0$ the function $u_\eta(x)=e^{-\eta x}u(x)$ lies in $L^1(\mathbb R)\cap L^2(\mathbb R)$, and the slice $F_\eta(\xi)=F(\xi-i\eta)$ is its unitary angular-frequency Fourier transform: $F_\eta=\mathcal F_2u_\eta$ almost everywhere. Consequently $\|F_\eta\|_2=\|u_\eta\|_2$, this norm increases to $\|u\|_2$ as $\eta\downarrow0$, so $\sup_{\eta>0}\|F_\eta\|_2=\|u\|_2$, and $F_\eta\to\mathcal F_2u$ in $L^2(\mathbb R)$ as $\eta\downarrow0$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $L^2(\mathbb R)$ and $L^1(\mathbb R)$ for Lebesgue measure and complex values.
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integral defining $F$.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): the unitary transform $\mathcal F_2$ with $n=1$, phase $e^{-ix\xi}$ and prefactor $(2\pi)^{-1/2}$.

## Proof depends on

- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the Cauchy–Schwarz bound that makes $|u|e^{-\eta x}$ and $|x||u|e^{-\eta x}$ integrable on $(0,\infty)$.
- [Integrability of a power times a stretched exponential](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-power-times-a-stretched-exponential.md): $x^je^{-2\eta x}$ is integrable on $(0,\infty)$ for $j=0,2$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative of $z\mapsto e^{-ixz}$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $z\mapsto e^{-ixz}$.
- [Modulus of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|e^{-ixz}|=e^{x\operatorname{Im}z}$.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): complex differentiability of $F$.
- [The L² Fourier transform agrees with the Fourier integral on L¹ ∩ L²](../the-l2-fourier-transform-agrees-with-the-fourier-integral-on-l1-cap-l2.md): the identification of $F_\eta$ with the transform of $u_\eta$.
- [$L^2$ Fourier transforms as limits of integrals over balls](../../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): $\mathcal F_2$ is a linear isometry.
- [Monotone convergence theorem with suprema](../../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md): $\|u_\eta\|_2\uparrow\|u\|_2$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $\|u_\eta-u\|_2\to0$.

## Expansion

- Formalize the horizontal slices of the half-line transform of a square-integrable function.

## Sources

- The result is derived here.

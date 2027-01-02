# Heat evolution of a Borel probability measure on the circle

Let $\mu$ be a Borel probability measure on the circle $\mathbb R/2\pi\mathbb Z$ (atoms allowed) and put $a_j=\int e^{-ijx}\,d\mu(x)$ for $j\in\mathbb Z$, so that $a_j=\hat\mu_{-j}$ in the convention of the linked coefficient page. Then $a_0=1$, $|a_j|\le1$ and $a_{-j}=\overline{a_j}$. For $t>0$ put

$$
u(t,x)=\sum_{j\in\mathbb Z}a_je^{-j^2t}e^{ijx}.
$$

For each fixed $t>0$ this series, and the series obtained by differentiating each term $k$ times in $x$, converge absolutely and uniformly in $x$ for every $k\ge0$. Hence $u(t,\cdot)$ is real-valued and infinitely differentiable, its $x$-derivatives are the termwise derivatives, and

$$
u(t,x)=\int H_t(x-y)\,d\mu(y),
$$

where $H_t$ is the heat kernel of the circle. Moreover $H_t$ is the periodized Gaussian, $H_t(x)=2\pi\sum_{\ell\in\mathbb Z}(4\pi t)^{-1/2}e^{-(x+2\pi\ell)^2/(4t)}$, so $H_t>0$ and $\frac1{2\pi}\int_{-\pi}^{\pi}H_t\,dx=1$. Hence $u(t,\cdot)>0$ is a probability density with respect to $dx/(2\pi)$. On $(0,\infty)\times\mathbb R$, $u$ is continuously differentiable in $t$ and satisfies $u_t=u_{xx}$, and for every continuous $2\pi$-periodic $\varphi$,

$$
\frac1{2\pi}\int_{-\pi}^{\pi}\varphi(x)\,u(t,x)\,dx\ \longrightarrow\ \int\varphi\,d\mu\qquad(t\downarrow0).
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)
- [Heat kernel on the circle](../convolutions-and-translates-on-the-circle/heat-kernel-on-the-circle.md)
- [Normalized Haar measure on the additive circle](../../fourier-basis-of-the-circle/normalized-haar.md): the probability measure $dx/(2\pi)$ on a period.

## Proof depends on

- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): $|a_j|\le\int|e^{-ijx}|\,d\mu=1$.
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): conjugation passes through the integral, so $a_{-j}=\overline{a_j}$.
- [Summable exp neg mul sq](../../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md): $\sum_je^{-j^2t/2}<\infty$, which with $|j|^ke^{-j^2t/2}$ bounded gives summable majorants for every derivative series.
- [A summable bound on the derivatives](../../../../calculus-in-normed-spaces/smooth-maps/termwise-differentiation-of-series/a-summable-bound-on-the-derivatives.md): differentiates the series termwise, once for each order.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): $\partial_x^ke^{ijx}=(ij)^ke^{ijx}$ for every $k$, with the chain rule, and likewise $\partial_te^{-j^2t}=-j^2e^{-j^2t}$.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for the inner affine maps $x\mapsto ijx$ and $t\mapsto-j^2t$.
- [The Weierstrass bound for an indexed family](../../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md): the summable majorants give uniform convergence of each derivative series, in $x$ and, for $t\ge t_1>0$, in $t$.
- [Fundamental solution of the heat equation](../../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel.md): the line heat kernel $(4\pi t)^{-1/2}e^{-x^2/(4t)}$.
- [The heat kernel is positive](../../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel-pos.md): it is positive.
- [The heat kernel has total mass one](../../../../partial-differential-equations/parabolic-equations/heat-equation/integral-heat-kernel.md): it has integral one on the line, so the periodization has mean one over a period.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): sums the nonnegative translates over $\ell$ and unfolds the period integral to the line.
- [Translation invariance of Lebesgue measure](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md): the translates $x+2\pi\ell$.
- [Fourier transform of a Gaussian on a real inner product space](../../../time-frequency-representations/gaussian-fourier-transform.md): for the angular frequency $j$, its formula evaluated at the frequency $j/(2\pi)$ gives the line Gaussian the transform $e^{-tj^2}$, so the periodization has the coefficients $e^{-tj^2}$.
- [Orthonormality of the circle characters](../../fourier-basis-of-the-circle/orthonormal.md): with period $2\pi$, gives the coefficients of the continuous series $H_t$ and the pairing $\frac1{2\pi}\int e^{ikx}u(t,x)\,dx=a_{-k}e^{-k^2t}$.
- [Fourier characters at a difference](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fourier-sub-eq.md): $e^{ij(x-y)}=e^{ijx}e^{-ijy}$, for the convolution.
- [Injectivity of the Fourier-coefficient map](../uniqueness-of-fourier-coefficients/fourier-coeff-injective.md): the continuous periodization and the series have the same Fourier coefficients, so they are equal.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): trigonometric polynomials approximate a continuous periodic test uniformly, which extends the initial trace from characters to continuous tests.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): integrates the uniformly bounded partial sums of $H_t(x-\cdot)$ against the finite measure $\mu$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.

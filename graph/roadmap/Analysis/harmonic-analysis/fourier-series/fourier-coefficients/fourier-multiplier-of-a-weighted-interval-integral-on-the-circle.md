# Fourier multiplier of a weighted interval integral on the circle

Let $L>0$, $0<r<L$, $k\in\mathbb R$, $\xi_n=2\pi n/L$, and for a continuous $L$-periodic $\varphi:\mathbb R\to\mathbb C$ and $n\in\mathbb Z$ put

$$
(\Phi_k\varphi)(x)=\int_0^re^{kt}\varphi(x+t)\,dt ,\qquad \varphi_n=\frac1L\int_0^L\varphi(x)e^{-i\xi_nx}\,dx .
$$

Then $\Phi_k\varphi$ is continuous and $L$-periodic, and for every $n\in\mathbb Z$, $(\Phi_k\varphi)_n=m_n\varphi_n$, where $m_n=\int_0^re^{(k+i\xi_n)t}dt$; thus $m_n=(e^{(k+i\xi_n)r}-1)/(k+i\xi_n)$ unless $k=n=0$, and $m_0=r$ when $k=0$. The multiplier vanishes exactly when $k=0$, $n\ne0$ and $nr/L\in\mathbb Z$. If $\varphi$ is $C^1$, then $\Phi_k\varphi$ is $C^1$ and

$$
(\partial+k)\Phi_k\varphi(x)=e^{kr}\varphi(x+r)-\varphi(x).
$$

## Depends on

- Fourier coefficients of a continuous $L$-periodic function, as above (plain text).

## Proof depends on

- [Circle Fourier coefficients over any period](../convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/circle-fourier-coefficients-over-any-period.md): Fourier coefficients may be computed over any period.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): exchanging the $x$ and $t$ integrals.
- The integral of a periodic function over a period is invariant under translation (Mathlib, `Function.Periodic.intervalIntegral_add_eq`).
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative of the complex exponential.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the integral of a derivative over an interval.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): differentiation in a parameter under a fixed-interval integral.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product rule in a normed algebra.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.

# Kernel formula for a Fourier multiplier with square-integrable symbol

**Lemma (Teschl, §7.3, Lemma 7.18 and (7.36), pp. 198–199).** Let $n\ge 1$ be an integer and let $m,u\in L^2(\mathbb R^n)$. With spatial variable $x\in\mathbb R^n$ and angular-frequency variable $p\in\mathbb R^n$, use the symmetric Fourier convention: for Schwartz functions $v$ and $h$,

$$
\widehat v(p)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{-ip\cdot x}v(x)\,dx,
\qquad
\check h(x)=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{ip\cdot x}h(p)\,dp.
$$

Define $\widehat u$ and $\check m$ by the continuous extensions of these transforms to $L^2(\mathbb R^n)$. Since $m\widehat u\in L^1(\mathbb R^n)$ by Cauchy–Schwarz, define its inverse transform for each $x\in\mathbb R^n$ by the absolutely convergent integral

$$
\mathcal F^{-1}(m\widehat u)(x):=(2\pi)^{-n/2}\int_{\mathbb R^n}e^{ip\cdot x}m(p)\widehat u(p)\,dp.
$$

Then for every $x\in\mathbb R^n$,

$$
\mathcal F^{-1}(m\widehat u)(x)=(2\pi)^{-n/2}\int_{\mathbb R^n}\check m(x-y)u(y)\,dy.
$$

## Depends on

- [Angular-frequency Fourier transform in square mean](angular-frequency-fourier-transform-in-square-mean.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../time-frequency-representations/plancherel-inner-product-identity.md): gives norm preservation after the frequency normalization below.
- [$L^2$ Fourier transforms as limits of integrals over balls](../time-frequency-representations/l2-fourier-transforms-as-limits-of-integrals-over-balls.md): relates the integral and square-mean conventions on $L^1\cap L^2$.

## Expansion

Use the inverse-transform form of Teschl's $L^2$ product-to-convolution identity (§7.1, Corollary 7.10, p. 192; §7.3, proof of Lemma 7.18, p. 199). The Cauchy–Schwarz estimate in Corollary 7.10 gives absolute convergence of the convolution at each $x$ and controls passage from Schwartz functions to $L^2$ inputs. To use cycle-frequency Plancherel in this passage, substitute $p=2\pi\xi$, where $\xi$ is the cycle frequency: the squared angular-frequency prefactor $(2\pi)^{-n}$ cancels the Jacobian $(2\pi)^n$ (§7.1, (7.3) and (7.10), pp. 187 and 190).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=210), 2nd ed., AMS Graduate Studies in Mathematics 157, §7.3, Lemma 7.18 and (7.36), pp. 198–199; §7.1, (7.3), p. 187; (7.9), p. 189; (7.10), Lemma 7.6 and (7.12), p. 190; and Corollary 7.10, p. 192.

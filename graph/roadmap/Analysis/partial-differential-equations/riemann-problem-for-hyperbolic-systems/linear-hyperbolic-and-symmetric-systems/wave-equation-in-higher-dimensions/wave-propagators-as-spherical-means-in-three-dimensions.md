# Wave propagators as spherical means in three dimensions

For $h\in L^2(\mathbb R^3)$ and $t\in\mathbb R$, let $M_th$ denote the mean over the sphere parametrized by $x+t\omega$ with $|\omega|=1$. The three-dimensional wave propagators satisfy

$$
 S(t)h=tM_th,\qquad C(t)h=\frac{d}{dt}\big(tM_th\big).
$$

These are identities in $L^2(\mathbb R^3)$; the derivative is taken in that space.

## Depends on

- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Spherical mean](spherical-mean.md)
- [Sine and cosine propagators for the free wave equation](sine-and-cosine-wave-propagators.md)

## Proof depends on

- [Change of variables to spherical coordinates](../../../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)
- [Fourier inversion formula](../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

- Use the unitary angular-frequency convention $\hat h(\xi)=(2\pi)^{-3/2}\int_{\mathbb R^3}e^{-ix\cdot\xi}h(x)\,dx$. Prove that for $M > 0$ the function $g_M = \mathcal F^{-1}\bigl[\tfrac{\sin(|\xi| t)}{|\xi|} 1_{|\xi| \le M}\bigr]$ on $\mathbb R^3$ is given for $x\ne0$ by $g_M(x) = (2\pi)^{-3/2} \tfrac{\pi}{|x|} k_M(|x|)$, where $k_M(r) = \int_{-M}^{M} [\cos((t - r)\alpha) - \cos((t + r)\alpha)]\, d\alpha$ (Driver, 2003, first proof of Theorem 47.4, pp. 977–978).
- First take a real-valued Schwartz function $h$. Prove that $\mathcal F^{-1}\bigl[\tfrac{\sin(|\xi| t)}{|\xi|} \hat h\bigr] = \lim_{M \to \infty} (2\pi)^{-3/2}\, g_M * h$, where $*$ is the convolution $(g * h)(x) = \int_{\mathbb R^3} g(x - y) h(y)\, dy$ (Driver, 2003, first proof of Theorem 47.4, p. 978).
- For such real $h$, prove that $(2\pi)^{-3/2} (g_M * h)(x) = \tfrac{1}{2\pi} \operatorname{Re} \int_{-M}^{M} \int_{-\infty}^{\infty} e^{i(t - \rho)\alpha} \rho (M_\rho h)(x)\, d\rho\, d\alpha$ (Driver, 2003, first proof of Theorem 47.4, p. 978).
- Prove that this expression tends to $t (M_t h)(x)$ as $M \to \infty$ (Driver, 2003, first proof of Theorem 47.4, p. 978).

## Sources

- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=199), UCSD lecture notes, June 9, 2003, §47.2, Theorem 47.4, pp. 977–978; Ch. 47, (47.2)–(47.4), p. 973 (solution in the $L^2$ sense).

# Ramp-filtered backprojection inversion

Every planar Schwartz function is recovered exactly from its Radon transform by multiplying the one-dimensional radial Fourier transform of each projection by the ramp filter $|k|$ and applying the backprojection operator.

**Theorem.** Let $\varphi \in \mathcal{S}(\mathbb{R}^2)$ be a complex-valued Schwartz function, let $R\varphi$ be its [planar Radon transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md), and let $\mathcal{F}_1$ denote the [one-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier1.md) in the radial variable $p$ with unitary frequency convention $\hat{g}(k) = \int_{\mathbb{R}} e^{-2\pi i p k} g(p)\,dp$. Define the ramp-filtered sinogram

$$(I^{-1} R\varphi)(p, \theta) = \int_{\mathbb{R}} |k|\,e^{2\pi i p k}\,\mathcal{F}_1(R\varphi(\cdot, \theta))(k)\,dk.$$

Then for every $x = (x_1, x_2) \in \mathbb{R}^2$, the [backprojection operator](backprojection-operator.md) recovers $\varphi$ exactly:

$$\varphi(x) = \int_0^\pi (I^{-1} R\varphi)(x_1 \cos\theta + x_2 \sin\theta, \theta)\,d\theta = R^*(I^{-1} R\varphi)(x).$$

**Proof sketch.** By two-dimensional Fourier inversion on $\mathcal{S}(\mathbb{R}^2)$ for the [two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md), $\varphi(x)$ equals the inverse integral of $\hat{\varphi}(\xi) e^{2\pi i x \cdot \xi}$ over $\mathbb{R}^2$. Changing to signed polar coordinates $\xi = (k\cos\theta, k\sin\theta)$ with $(k, \theta) \in \mathbb{R} \times [0, \pi)$ introduces the Jacobian $d\xi = |k|\,dk\,d\theta$:

$$\varphi(x) = \int_0^\pi \int_{\mathbb{R}} |k|\,e^{2\pi i k (x_1 \cos\theta + x_2 \sin\theta)}\,\hat{\varphi}(k\cos\theta, k\sin\theta)\,dk\,d\theta.$$

By the [Fourier slice theorem](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon-can-be-diagonalized-and-pseudo-inv.md),

$$\hat{\varphi}(k\cos\theta, k\sin\theta) = \mathcal{F}_1\bigl(R\varphi(\cdot, \theta)\bigr)(k)$$

for every $k, \theta \in \mathbb{R}$. Recognizing the inner $k$-integral as $(I^{-1} R\varphi)(x_1\cos\theta + x_2\sin\theta, \theta)$ and the outer $\theta$-integral as $R^*$ completes the proof.

## Remarks

With the alternative angular-frequency convention $\tilde{g}(\omega) = \int_{\mathbb{R}} e^{-i p \omega} g(p)\,dp$, the inverse Fourier transform carries a factor $(2\pi)^{-1}$ and the formula reads

$$\varphi(x) = \frac{1}{4\pi^2} \int_0^\pi \int_{\mathbb{R}} |\omega|\,e^{i\omega(x \cdot \theta)}\,\widetilde{R\varphi}(\omega, \theta)\,d\omega\,d\theta,$$

where the polar Jacobian $|k|$ (or $|\omega|$) multiplies high spatial frequencies linearly.

## Depends on

- [Radon transform on the plane](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md)
- [One-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier1.md)
- [Two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md)
- [Backprojection operator](backprojection-operator.md)

## Proof depends on

- [Fourier slice theorem and injectivity of the Radon transform on Schwartz functions](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon-can-be-diagonalized-and-pseudo-inv.md)
- [Backprojection operator](backprojection-operator.md)
- [One-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier1.md)
- [Two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md)

## Sources

- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM Classics in Applied Mathematics 32 (2001), Chapter II (Radon inversion formula in dimension $n = 2$), <https://doi.org/10.1137/1.9780898719284>.
- A. C. Kak and M. Slaney, *Principles of Computerized Tomographic Imaging*, SIAM Classics in Applied Mathematics 33 (2001), Chapter 3 (filtered backprojection reconstruction), <https://doi.org/10.1137/1.9780898719277>.
- C. L. Epstein, *Introduction to the Mathematics of Medical Imaging*, 2nd ed., SIAM (2008), Chapter 6 (filtered backprojection formula), <https://doi.org/10.1137/1.9780898717792>.

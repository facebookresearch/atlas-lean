# One-sided spectrum, isometry, and quadrature orthogonality of the analytic signal

For every real $L^2(\mathbb{R})$ signal, the Gabor analytic signal eliminates all negative frequencies while doubling positive frequencies, its real and Hilbert components are orthogonal with equal energy, and the analytic energy is twice the signal energy.

**Theorem.** Let $x \in L^2(\mathbb{R}, \mathbb{R})$ with Hilbert transform $\mathcal{H}[x]$ and analytic signal $x_a = x + i\,\mathcal{H}[x]$. Then:

1. **One-sided Fourier spectrum:** For almost every $\xi \in \mathbb{R}$,

$$
\widehat{x_a}(\xi) = \bigl(1 + \operatorname{sgn}(\xi)\bigr)\,\hat{x}(\xi) = \begin{cases} 2\,\hat{x}(\xi), & \xi > 0, \\ 0, & \xi < 0. \end{cases}
$$

2. **$L^2$-isometry, skew-adjointness, and anti-involution:** $\|\mathcal{H}[x]\|_{L^2} = \|x\|_{L^2}$, $\mathcal{H}^* = -\mathcal{H}$ (skew-adjoint on $L^2(\mathbb{R})$), and $\mathcal{H}[\mathcal{H}[x]] = -x$ in $L^2(\mathbb{R})$.

3. **Quadrature orthogonality and energy doubling:** $\langle x, \mathcal{H}[x] \rangle_{L^2} = 0$ and $\|x_a\|_{L^2}^2 = \|x\|_{L^2}^2 + \|\mathcal{H}[x]\|_{L^2}^2 = 2\,\|x\|_{L^2}^2$.

**Proof sketch.** Linearity of the Fourier transform yields $\widehat{x_a}(\xi) = \hat{x}(\xi) + i(-i\,\operatorname{sgn}(\xi))\hat{x}(\xi) = (1 + \operatorname{sgn}(\xi))\hat{x}(\xi)$ a.e. Since $|-i\,\operatorname{sgn}(\xi)| = 1$ and $(-i\,\operatorname{sgn}(\xi))^2 = -1$ for $\xi \ne 0$, Plancherel's theorem gives $\|\mathcal{H}[x]\|_{L^2} = \|x\|_{L^2}$ and $\mathcal{H}^2 = -I$. Because $x$ is real, $|\hat{x}(-\xi)|^2 = |\hat{x}(\xi)|^2$ is even while $\operatorname{sgn}(\xi)$ is odd, so $\langle x, \mathcal{H}[x]\rangle_{L^2} = \int_{\mathbb{R}} i\,\operatorname{sgn}(\xi)|\hat{x}(\xi)|^2\,d\xi = 0$, whence $\|x_a\|_{L^2}^2 = 2\|x\|_{L^2}^2$.

## Depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Proof depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Sources

- S. Mallat, *A Wavelet Tour of Signal Processing*, 3rd ed., Academic Press, 2009, Section 4.3.2, Theorem 4.2, [doi:10.1016/B978-0-12-374370-1.X0001-8](https://doi.org/10.1016/B978-0-12-374370-1.X0001-8).
- B. Boashash, "Estimating and interpreting the instantaneous frequency of a signal. Part 1: Fundamentals", *Proceedings of the IEEE* 80(4) (1992), 520–538, [doi:10.1109/5.135376](https://doi.org/10.1109/5.135376).

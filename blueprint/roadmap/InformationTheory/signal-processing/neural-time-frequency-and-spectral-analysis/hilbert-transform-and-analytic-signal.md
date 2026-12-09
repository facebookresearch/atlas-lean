# Hilbert transform and Gabor analytic signal

The Hilbert transform shifts every positive frequency of a real finite-energy signal by $-\pi/2$ and every negative frequency by $+\pi/2$, pairing the signal with its quadrature component to define the Gabor analytic signal, instantaneous amplitude, and instantaneous phase.

**Definition.** Let $x \in L^2(\mathbb{R}, \mathbb{R})$ be a real-valued square-integrable signal with Fourier transform $\hat{x}(\xi) = \int_{\mathbb{R}} x(t)\,e^{-2\pi i t \xi}\,dt$ (extended unitarily to $L^2(\mathbb{R})$). The **Hilbert transform** $\mathcal{H}[x] \in L^2(\mathbb{R}, \mathbb{R})$ is defined in the frequency domain by the bounded Fourier multiplier

$$
\widehat{\mathcal{H}[x]}(\xi) = -i\,\operatorname{sgn}(\xi)\,\hat{x}(\xi) \qquad \text{for a.e. } \xi \in \mathbb{R},
$$

where $\operatorname{sgn}(\xi) = 1$ for $\xi > 0$, $-1$ for $\xi < 0$, and $0$ at $\xi = 0$ (equivalently, on Schwartz functions, by the Cauchy principal value $\mathcal{H}[x](t) = \frac{1}{\pi}\lim_{\varepsilon \downarrow 0}\int_{|t-\tau| > \varepsilon} \frac{x(\tau)}{t - \tau}\,d\tau$). The **Gabor analytic signal** associated with $x$ is the complex-valued function

$$
x_a(t) = x(t) + i\,\mathcal{H}[x](t).
$$

Its **instantaneous amplitude** (envelope) is $A(t) = |x_a(t)| \ge 0$, and at every point $t$ where $x_a(t) \ne 0$, its **instantaneous phase** is $\phi(t) = \arg(x_a(t)) \in (-\pi, \pi]$ satisfying $x_a(t) = A(t) e^{i\phi(t)}$.

## Expansion

Statement prerequisites:

- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

Proof prerequisites:

- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- D. Gabor, "Theory of communication", *Journal of the Institution of Electrical Engineers* 93(26) (1946), 429–457, Part 1, Section 1.2, [doi:10.1049/ji-3-2.1946.0074](https://doi.org/10.1049/ji-3-2.1946.0074).
- S. Mallat, *A Wavelet Tour of Signal Processing: The Sparse Way*, 3rd ed., Academic Press, 2009, Section 4.3.2, [doi:10.1016/B978-0-12-374370-1.X0001-8](https://doi.org/10.1016/B978-0-12-374370-1.X0001-8).
- L. Cohen, *Time-Frequency Analysis*, Prentice Hall, 1995, Chapter 2.

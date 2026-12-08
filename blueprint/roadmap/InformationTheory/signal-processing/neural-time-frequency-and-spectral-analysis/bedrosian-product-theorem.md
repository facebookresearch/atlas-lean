# Bedrosian's product theorem for modulated neural oscillations

When a low-pass envelope and a high-pass carrier have non-overlapping Fourier supports separated by a cutoff frequency, the Hilbert transform passes across the low-pass factor, enabling exact analytic envelope and phase demodulation.

**Theorem (Bedrosian 1963).** Let $f, g \in L^2(\mathbb{R}, \mathbb{R})$ with product $f g \in L^2(\mathbb{R}, \mathbb{R})$ (for example, $f \in L^2 \cap L^\infty$ or $\hat{f}, \hat{g} \in L^1(\mathbb{R})$). Suppose there exists a threshold frequency $\Omega > 0$ such that the Fourier supports satisfy

$$
\operatorname{supp}(\hat{f}) \subseteq [-\Omega, \Omega], \qquad \operatorname{supp}(\hat{g}) \subseteq \{\xi \in \mathbb{R} : |\xi| \ge \Omega\}.
$$

Then

$$
\mathcal{H}[f g] = f\,\mathcal{H}[g] \qquad \text{in } L^2(\mathbb{R}).
$$

In particular, for any bandlimited envelope $A \in L^2(\mathbb{R}, \mathbb{R})$ with $\operatorname{supp}(\hat{A}) \subseteq [-\Omega, \Omega]$ and carrier frequency $f_0 > \Omega$, the modulated complex signal $z(t) = A(t) e^{i(2\pi f_0 t + \phi_0)} \in L^2(\mathbb{R}, \mathbb{C})$ has Fourier support inside $[f_0 - \Omega, f_0 + \Omega] \subset (0, \infty)$ and is therefore strictly analytic, giving $\mathcal{H}[A(t)\cos(2\pi f_0 t + \phi_0)] = A(t)\sin(2\pi f_0 t + \phi_0)$ in $L^2(\mathbb{R})$ directly (without requiring $\cos(2\pi f_0 t + \phi_0) \in L^2$).

**Proof sketch.** By the convolution theorem, $\widehat{f g}(\xi) = (\hat{f} * \hat{g})(\xi) = \int_{\mathbb{R}} \hat{f}(u)\,\hat{g}(\xi - u)\,du$. Whenever $|u| \le \Omega$ and $|\xi - u| \ge \Omega$, $\xi$ and $\xi - u$ have the exact same sign (except on the measure-zero boundary $\xi = 0$ where $|u| = |\xi - u| = \Omega$). Therefore $-i\,\operatorname{sgn}(\xi)\,\hat{f}(u)\,\hat{g}(\xi - u) = \hat{f}(u)\bigl(-i\,\operatorname{sgn}(\xi - u)\,\hat{g}(\xi - u)\bigr)$ almost everywhere, so $\widehat{\mathcal{H}[fg]} = \hat{f} * \widehat{\mathcal{H}[g]} = \widehat{f\,\mathcal{H}[g]}$.

## Depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)

## Proof depends on

- [Hilbert transform and Gabor analytic signal](hilbert-transform-and-analytic-signal.md)
- [One-sided spectrum, isometry, and quadrature orthogonality of the analytic signal](analytic-signal-one-sided-spectrum-and-orthogonality.md)
- [Convolution theorem](../../../Analysis/harmonic-analysis/fourier-transform/convolution-theorem.md)

## Sources

- E. Bedrosian, "A product theorem for Hilbert transforms", *Proceedings of the IEEE* 51(5) (1963), 868–869, [doi:10.1109/PROC.1963.2308](https://doi.org/10.1109/PROC.1963.2308).
- S. Mallat, *A Wavelet Tour of Signal Processing*, 3rd ed., Academic Press, 2009, Section 4.3.2, [doi:10.1016/B978-0-12-374370-1.X0001-8](https://doi.org/10.1016/B978-0-12-374370-1.X0001-8).

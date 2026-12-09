# Hilbert transform and Gabor analytic signal

The Hilbert transform shifts every positive frequency of a real finite-energy signal by $-\pi/2$ and every negative frequency by $+\pi/2$, pairing the signal with its quadrature component to define the Gabor analytic signal, instantaneous amplitude, and instantaneous phase.

**Definition.** Let $x \in L^2(\mathbb{R}, \mathbb{R})$ be a real-valued square-integrable signal with Fourier transform $\hat{x}(\xi) = \int_{\mathbb{R}} x(t)\,e^{-2\pi i t \xi}\,dt$ (extended unitarily to $L^2(\mathbb{R})$). The **Hilbert transform** $\mathcal{H}[x] \in L^2(\mathbb{R}, \mathbb{R})$ is defined in the frequency domain by the bounded Fourier multiplier

$$
\widehat{\mathcal{H}[x]}(\xi) = -i\,\operatorname{sgn}(\xi)\,\hat{x}(\xi) \qquad \text{for a.e. } \xi \in \mathbb{R},
$$

where $\operatorname{sgn}(\xi)$ is $1$ at positive frequencies, $-1$ at negative frequencies, and $0$ at zero. If a Schwartz function $f$ represents $x$, then for almost every $t$,

$$
\mathcal H[x](t)=\frac{1}{\pi}\lim_{\varepsilon\downarrow0}\int_{|t-s|>\varepsilon}\frac{f(s)}{t-s}\,ds.
$$

The **Gabor analytic signal** is the element $x_a=x+i\mathcal H[x]$ of $L^2(\mathbb R,\mathbb C)$. For the chosen representative of $x_a$, its **instantaneous amplitude** is $A(t)=|x_a(t)|$. Where $x_a(t)\ne0$, its **instantaneous phase** is $\phi(t)=\arg x_a(t)\in(-\pi,\pi]$, and $x_a(t)=A(t)e^{i\phi(t)}$.

## Sources

- D. Gabor, "Theory of communication", *Journal of the Institution of Electrical Engineers* 93(26) (1946), 429–457, Part 1, Section 1.2, [doi:10.1049/ji-3-2.1946.0074](https://doi.org/10.1049/ji-3-2.1946.0074).
- S. Mallat, *A Wavelet Tour of Signal Processing: The Sparse Way*, 3rd ed., Academic Press, 2009, Section 4.3.2, [doi:10.1016/B978-0-12-374370-1.X0001-8](https://doi.org/10.1016/B978-0-12-374370-1.X0001-8).
- L. Cohen, *Time-Frequency Analysis*, Prentice Hall, 1995, Chapter 2.

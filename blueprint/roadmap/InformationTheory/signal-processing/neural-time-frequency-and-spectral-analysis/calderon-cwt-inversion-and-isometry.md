# Calderón–Grossmann–Morlet CWT isometry and inversion formula

For any admissible mother wavelet with balanced positive and negative frequency admissibility constants (in particular every real admissible wavelet), the continuous wavelet transform is a scaled isometric embedding into $L^2(\mathbb{R} \times \mathbb{R}_{>0}, du\,ds/s^2)$ with an explicit $L^2$ reconstruction formula.

**Theorem (Grossmann–Morlet 1984; Daubechies 1992).** Let $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ be an admissible mother wavelet such that the half-line admissibility integrals agree:

$$
C_\psi^+ = \int_0^{\infty} \frac{|\hat{\psi}(\omega)|^2}{\omega}\,d\omega = \int_{-\infty}^0 \frac{|\hat{\psi}(\omega)|^2}{|\omega|}\,d\omega = C_\psi^- \in (0, \infty)
$$

(which holds automatically whenever $\psi$ is real-valued, with $C_\psi^+ = C_\psi^- = C_\psi / 2$). Then for all $f, g \in L^2(\mathbb{R}, \mathbb{C})$:

1. **Resolution of the identity (Plancherel isometry):**

$$
\int_0^{\infty} \int_{-\infty}^{\infty} W_\psi f(u, s)\,\overline{W_\psi g(u, s)}\,\frac{du\,ds}{s^2} = C_\psi^+\,\langle f, g \rangle_{L^2(\mathbb{R})}.
$$

2. **$L^2$ reconstruction:** The truncated integrals $f_{\varepsilon, A}(t) = \frac{1}{C_\psi^+}\int_{\varepsilon}^A \int_{-\infty}^{\infty} W_\psi f(u, s)\,\psi_{u,s}(t)\,\frac{du\,ds}{s^2}$ converge to $f$ in $L^2(\mathbb{R})$ as $\varepsilon \downarrow 0$ and $A \to \infty$. If instead $\psi$ is an analytic wavelet ($\hat{\psi}(\omega) = 0$ for $\omega < 0$, $0 < C_\psi^+ < \infty$), the same identities hold for real signals $f \in L^2(\mathbb{R}, \mathbb{R})$ with $f$ replaced by its analytic signal $f_a$ (or taking $2\operatorname{Re}$ of the reconstruction, divided by $C_\psi^+$).

**Proof sketch.** For fixed $s > 0$, $W_\psi f(\cdot, s)$ is the convolution of $f$ with $\tilde{\psi}_s(t) = s^{-1/2}\overline{\psi(-t/s)}$, whose angular Fourier transform is $\sqrt{s}\,\overline{\hat{\psi}(s\omega)}$. Applying Plancherel's theorem in $u$ and Tonelli/Fubini in $(\omega, s)$ yields

$$
\int_0^{\infty} \int_{-\infty}^{\infty} W_\psi f(u,s)\,\overline{W_\psi g(u,s)}\,\frac{du\,ds}{s^2} = \frac{1}{2\pi}\int_{-\infty}^{\infty} \hat{f}(\omega)\overline{\hat{g}(\omega)}\left(\int_0^{\infty} \frac{|\hat{\psi}(s\omega)|^2}{s}\,ds\right)d\omega.
$$

The substitution $v = s|\omega|$ evaluates the inner integral to $C_\psi^+$ for $\omega > 0$ and $C_\psi^-$ for $\omega < 0$, proving part 1; polarization and dominated convergence in frequency establish $L^2$ convergence in part 2.

## Depends on

- [Continuous wavelet transform and Calderón admissibility](continuous-wavelet-transform-and-admissibility.md)

## Proof depends on

- [Continuous wavelet transform and Calderón admissibility](continuous-wavelet-transform-and-admissibility.md)
- [Convolution theorem](../../../Analysis/harmonic-analysis/fourier-transform/convolution-theorem.md)

## Sources

- A. Grossmann and J. Morlet, "Decomposition of Hardy functions into square integrable wavelets of constant shape", *SIAM Journal on Mathematical Analysis* 15(4) (1984), 723–736, Section 2, [doi:10.1137/0515056](https://doi.org/10.1137/0515056).
- I. Daubechies, *Ten Lectures on Wavelets*, SIAM, 1992, Proposition 2.4.1 and Theorem 2.4.2, [doi:10.1137/1.9781611970104](https://doi.org/10.1137/1.9781611970104).
- S. Mallat, *A Wavelet Tour of Signal Processing*, 3rd ed., Academic Press, 2009, Theorem 4.4.

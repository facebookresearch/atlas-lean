# Two-pulse Gaussian STFT and Bargmann–Fock representation

For the standard Gaussian $g(x) = e^{-\pi x^2}$ and separation $a > 0$, the symmetric and antisymmetric two-pulse signals $f_\pm(x) = g(x - a) \pm g(x + a)$ have closed-form Gaussian STFT and Bargmann–Fock hyperbolic representations and maintain an exact, $a$-independent quotient separation $d_\sim(f_+, f_-) = 2\|g\|_{L^2(\mathbb{R})}$.

Let $g(t) = e^{-\pi t^2}$ on $\mathbb{R}$ (so $\|g\|_{L^2(\mathbb{R})}^2 = 2^{-1/2}$ and $\|g\|_{L^2(\mathbb{R})} = 2^{-1/4}$), let $\phi(t) = 2^{1/4} g(t)$ be the unit-norm Gaussian, and for $a > 0$ define

$$
f_+(t) = g(t - a) + g(t + a), \qquad f_-(t) = g(t - a) - g(t + a).
$$

1. **Exact Gaussian-window STFT.** By linearity and the shifted Gaussian STFT formula, every $(x, \omega) \in \mathbb{R}^2$ satisfies

$$
V_g f_\pm(x, \omega) = \frac{1}{\sqrt{2}}\,e^{-\pi i x \omega}\,e^{-\frac{\pi}{2}(x^2 + \omega^2 + a^2)}\,\Bigl(e^{\pi a(x - i\omega)} \pm e^{-\pi a(x - i\omega)}\Bigr).
$$

2. **Exact Bargmann–Fock representation.** For every $z = x + i\omega \in \mathbb{C}$, the Bargmann transforms of $f_+$ and $f_-$ are

$$
(\mathcal{B} f_+)(z) = 2^{3/4}\,e^{-\frac{\pi}{2} a^2} \cosh(\pi a z), \qquad (\mathcal{B} f_-)(z) = 2^{3/4}\,e^{-\frac{\pi}{2} a^2} \sinh(\pi a z),
$$

with $V_g f_\pm(x, -\omega) = 2^{-1/4} e^{\pi i x\omega} e^{-\frac{\pi}{2}|z|^2} (\mathcal{B} f_\pm)(z)$.

3. **Exact phase-invariant $L^2$ distance.** Since $g_a = T_a g$ and $g_{-a} = T_{-a} g$ are real-valued with $\|g_{\pm a}\|_{L^2} = \|g\|_{L^2}$ and $\operatorname{Re}(\overline{(1 - e^{i\theta})}(1 + e^{i\theta})) = \operatorname{Re}(2i\sin\theta) = 0$ identically for all $\theta \in \mathbb{R}$, the cross-term vanishes for every phase angle $\theta$, yielding the exact identity

$$
\|f_+ - e^{i\theta} f_-\|_{L^2(\mathbb{R})}^2 = \bigl(|1 - e^{i\theta}|^2 + |1 + e^{i\theta}|^2\bigr)\|g\|_{L^2(\mathbb{R})}^2 = 4\|g\|_{L^2(\mathbb{R})}^2
$$

for all $\theta \in \mathbb{R}$ and all $a > 0$, whence $d_\sim(f_+, f_-) = 2\|g\|_{L^2(\mathbb{R})} = 2^{3/4}$. Meanwhile, $\|f_\pm\|_{L^2(\mathbb{R})}^2 = 2(1 \pm e^{-2\pi a^2})\|g\|_{L^2(\mathbb{R})}^2$; for the $2^{-1/2}$-normalized pulses $\tilde{f}_\pm = 2^{-1/2} f_\pm$ (whose $L^2$ norms approach $\|g\|_{L^2}$ as $a \to \infty$), the exact quotient separation is $d_\sim(\tilde{f}_+, \tilde{f}_-) = \sqrt{2}\|g\|_{L^2(\mathbb{R})}$.

## Depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)
- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- R. Alaifari, I. Daubechies, P. Grohs, and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, §2, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7).
- R. Alaifari and P. Grohs, *Gabor phase retrieval is severely ill-posed*, Appl. Comput. Harmon. Anal. 50 (2021), 401–419, §2, [doi:10.1016/j.acha.2019.09.003](https://doi.org/10.1016/j.acha.2019.09.003).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, §4, [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).

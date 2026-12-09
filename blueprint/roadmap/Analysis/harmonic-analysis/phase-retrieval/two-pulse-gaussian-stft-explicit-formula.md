# Two-pulse Gaussian STFT and its constant quotient separation

For the standard Gaussian $g(x) = e^{-\pi x^2}$ and separation $a > 0$, the symmetric and antisymmetric two-pulse signals $f_\pm(x) = g(x - a) \pm g(x + a)$ have a closed-form Gaussian STFT and maintain an exact, $a$-independent quotient separation $d_\sim(f_+, f_-) = 2\|g\|_{L^2(\mathbb{R})}$.

Let $g(t) = e^{-\pi t^2}$ on $\mathbb{R}$ (so $\|g\|_{L^2(\mathbb{R})}^2 = 2^{-1/2}$ and $\|g\|_{L^2(\mathbb{R})} = 2^{-1/4}$), let $\phi(t) = 2^{1/4} g(t)$ be the unit-norm Gaussian, and for $a > 0$ define

$$
f_+(t) = g(t - a) + g(t + a), \qquad f_-(t) = g(t - a) - g(t + a).
$$

1. **Exact Gaussian-window STFT.** By linearity and the shifted Gaussian STFT formula, every $(x, \omega) \in \mathbb{R}^2$ satisfies

$$
V_g f_\pm(x, \omega) = \frac{1}{\sqrt{2}}\,e^{-\pi i x \omega}\,e^{-\frac{\pi}{2}(x^2 + \omega^2 + a^2)}\,\Bigl(e^{\pi a(x - i\omega)} \pm e^{-\pi a(x - i\omega)}\Bigr).
$$

2. **Exact phase-invariant $L^2$ distance.** Since $g_a = T_a g$ and $g_{-a} = T_{-a} g$ are real-valued with $\|g_{\pm a}\|_{L^2} = \|g\|_{L^2}$ and $\operatorname{Re}(\overline{(1 - e^{i\theta})}(1 + e^{i\theta})) = \operatorname{Re}(2i\sin\theta) = 0$ identically for all $\theta \in \mathbb{R}$, the cross-term vanishes for every phase angle $\theta$, yielding the exact identity

$$
\|f_+ - e^{i\theta} f_-\|_{L^2(\mathbb{R})}^2 = \bigl(|1 - e^{i\theta}|^2 + |1 + e^{i\theta}|^2\bigr)\|g\|_{L^2(\mathbb{R})}^2 = 4\|g\|_{L^2(\mathbb{R})}^2
$$

for all $\theta \in \mathbb{R}$ and all $a > 0$, whence $d_\sim(f_+, f_-) = 2\|g\|_{L^2(\mathbb{R})} = 2^{3/4}$.

## Depends on

- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)
- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

- [Bargmann transform and Gaussian Short-Time Fourier Transform](../time-frequency-representations/bargmann-transform-and-gaussian-stft.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)

## Sources

- R. Alaifari and P. Grohs, *Gabor phase retrieval is severely ill-posed*, Appl. Comput. Harmon. Anal. 50 (2021), 401–419, §3.1, (3.2)–(3.4), and Lemma 4.1, [doi:10.1016/j.acha.2019.09.003](https://doi.org/10.1016/j.acha.2019.09.003).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, Remark 2.19, [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).

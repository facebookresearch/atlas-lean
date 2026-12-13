# Super-exponential instability of two-pulse Gabor phase retrieval

For the two-pulse Gaussian signals $f_\pm(x) = g(x - a) \pm g(x + a)$ ($g(x) = e^{-\pi x^2}$, $a > 0$), the $L^2(\mathbb{R}^2)$ spectrogram discrepancy decays like $e^{-\pi a^2 / 2}$ up to a factor polynomial in $a$, while the distance between the signals up to sign grows exponentially in $a^2$ relative to the $W^{1,2}$ spectrogram discrepancy (Alaifari–Grohs).

Let $g(t) = \varphi(t) = e^{-\pi t^2}$ be the Gaussian window of Alaifari–Grohs (not normalized: $\|\varphi\|_{L^2(\mathbb{R})} = 2^{-1/4}$), $a > 0$, and $f_\pm(t) = g(t - a) \pm g(t + a)$; up to the sign of $f_-$, which does not change $|V_\varphi f_-|$, these are the signals $f_a^\pm$ of Alaifari–Grohs, §3.1.

1. **Spectrogram bound (Alaifari–Grohs, Lemma 4.3).**

$$
\bigl\| |V_\varphi f_+| - |V_\varphi f_-| \bigr\|_{L^2(\mathbb{R}^2)} \le 2\sqrt{1 + 2a^2\pi}\,e^{-a^2\pi/2}.
$$

2. **Severe ill-posedness (Alaifari–Grohs, Proposition 3.1 and Corollary 3.2).** For every $k \in (0, \pi/2)$,

$$
\min_{\tau \in \{\pm 1\}} \|f_+ - \tau f_-\|_{L^2(\mathbb{R})} \ge \widetilde{C}\, e^{k a^2}\, \bigl\| |V_\varphi f_+| - |V_\varphi f_-| \bigr\|_{W^{1,2}(\mathbb{R}^2)},
$$

with a constant $\widetilde{C} > 0$ that may depend on $k$ but not on $a$ (Alaifari–Grohs print the constant as independent of $k$ as well).

## Depends on

- [Two-pulse Gaussian STFT and its constant quotient separation](two-pulse-gaussian-stft-explicit-formula.md)
- [Global uniqueness of continuous Gaussian Gabor phase retrieval](gabor-phase-retrieval-uniqueness-on-phase-space.md)

## Proof depends on

- [Two-pulse Gaussian STFT and its constant quotient separation](two-pulse-gaussian-stft-explicit-formula.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Global uniqueness of continuous Gaussian Gabor phase retrieval](gabor-phase-retrieval-uniqueness-on-phase-space.md)

## Sources

- R. Alaifari and P. Grohs, *Gabor phase retrieval is severely ill-posed*, Appl. Comput. Harmon. Anal. 50 (2021), 401–419, Lemmas 4.2–4.3, Proposition 3.1 and Corollary 3.2, [doi:10.1016/j.acha.2019.09.003](https://doi.org/10.1016/j.acha.2019.09.003).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, Remark 2.19, [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).

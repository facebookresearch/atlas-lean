# Super-exponential instability of two-pulse Gabor phase retrieval

For the two-pulse Gaussian signals $f_\pm(x) = g(x - a) \pm g(x + a)$ ($g(x) = e^{-\pi x^2}$, $a > 0$), the $L^2(\mathbb{R}^2)$ spectrogram discrepancy decays as $O(e^{-\pi a^2 / 2})$ while the quotient distance stays constant, proving unbounded Lipschitz instability of continuous Gabor phase retrieval despite global uniqueness.

Let $g(t) = e^{-\pi t^2}$, $a > 0$, and $f_\pm(t) = g(t - a) \pm g(t + a)$. Writing $u(x, \omega) = V_g(T_a g)(x, \omega)$ and $v(x, \omega) = V_g(T_{-a} g)(x, \omega)$ gives $|u(x, \omega)| = 2^{-1/2} e^{-\frac{\pi}{2}((x - a)^2 + \omega^2)}$ and $|v(x, \omega)| = 2^{-1/2} e^{-\frac{\pi}{2}((x + a)^2 + \omega^2)}$, so $\min(|u(x, \omega)|, |v(x, \omega)|) = 2^{-1/2} e^{-\frac{\pi}{2}((|x| + a)^2 + \omega^2)}$.

1. **Super-exponential $L^2$ spectrogram bound.** For any $u, v \in \mathbb{C}$, the triangle inequality gives $|u + v| + |u - v| \ge 2\max(|u|, |v|)$ and hence $||u + v| - |u - v|| = 4|\operatorname{Re}(u\bar{v})| / (|u + v| + |u - v|) \le 2\min(|u|, |v|)$ (trivially at $u = v = 0$). Applying this pointwise yields, for every $(x, \omega) \in \mathbb{R}^2$,

$$
\bigl| |V_g f_+(x, \omega)| - |V_g f_-(x, \omega)| \bigr| \le \sqrt{2}\,e^{-\frac{\pi}{2}((|x| + a)^2 + \omega^2)}.
$$

Squaring and integrating over $\mathbb{R}^2$ (using $\int_{\mathbb{R}} e^{-\pi \omega^2}\,d\omega = 1$ and the Gaussian tail estimate $\int_a^\infty e^{-\pi s^2}\,ds = \frac{1}{2}\operatorname{erfc}(\sqrt{\pi}\,a) \le \min\bigl(\frac{1}{2}, \frac{1}{2\pi a}\bigr) e^{-\pi a^2}$) yields

$$
\bigl\| |V_g f_+| - |V_g f_-| \bigr\|_{L^2(\mathbb{R}^2)} \le \sqrt{2\operatorname{erfc}(\sqrt{\pi}\,a)} \le \sqrt{2}\,e^{-\pi a^2 / 2}
$$

(and also $\le \sqrt{2 / (\pi a)}\,e^{-\pi a^2 / 2}$ for every $a > 0$).

2. **Severe instability despite uniqueness.** Combining this decay with the exact quotient separation $d_\sim(f_+, f_-) = 2\|g\|_{L^2(\mathbb{R})} = 2^{3/4}$ shows that for every $a > 0$,

$$
\frac{\inf_{\theta \in \mathbb{R}} \|f_+ - e^{i\theta} f_-\|_{L^2(\mathbb{R})}}{\bigl\| |V_g f_+| - |V_g f_-| \bigr\|_{L^2(\mathbb{R}^2)}} \ge \sqrt{2}\,\|g\|_{L^2(\mathbb{R})}\,e^{\pi a^2 / 2} = 2^{1/4}\,e^{\pi a^2 / 2} \xrightarrow{a \to \infty} +\infty.
$$

For the $2^{-1/2}$-normalized pulses $\tilde{f}_\pm = 2^{-1/2} f_\pm$ with unit-norm window $\phi = 2^{1/4} g$, one has $V_\phi \tilde{f}_\pm = 2^{-1/4} V_g f_\pm$, so $\||V_\phi \tilde{f}_+| - |V_\phi \tilde{f}_-|\|_{L^2(\mathbb{R}^2)} \le 2^{1/4} e^{-\pi a^2 / 2}$ while $d_\sim(\tilde{f}_+, \tilde{f}_-) = \sqrt{2}\|g\|_{L^2(\mathbb{R})} = 2^{1/4}$, giving the ratio lower bound $e^{\pi a^2 / 2} \to +\infty$. Therefore, although $|V_g f|$ determines $f \in L^2(\mathbb{R})$ uniquely up to global phase on $\mathbb{R}^2$, the inverse phase-retrieval map on $L^2(\mathbb{R})$ is not uniformly Lipschitz continuous (nor even uniformly Hölder continuous of any positive exponent).

## Depends on

- [Two-pulse Gaussian STFT and Bargmann–Fock representation](two-pulse-gaussian-stft-explicit-formula.md)
- [Global uniqueness of continuous Gaussian Gabor phase retrieval](gabor-phase-retrieval-uniqueness-on-phase-space.md)

## Proof depends on

- [Two-pulse Gaussian STFT and Bargmann–Fock representation](two-pulse-gaussian-stft-explicit-formula.md)
- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md)
- [Global uniqueness of continuous Gaussian Gabor phase retrieval](gabor-phase-retrieval-uniqueness-on-phase-space.md)

## Sources

- R. Alaifari, I. Daubechies, P. Grohs, and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, §2, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7).
- R. Alaifari and P. Grohs, *Gabor phase retrieval is severely ill-posed*, Appl. Comput. Harmon. Anal. 50 (2021), 401–419, Theorem 2.1, [doi:10.1016/j.acha.2019.09.003](https://doi.org/10.1016/j.acha.2019.09.003).
- P. Grohs, S. Koppensteiner, and M. Rathmair, *Phase retrieval: Uniqueness and stability*, SIAM Rev. 62 (2020), 301–350, §4, [doi:10.1137/19M1256865](https://doi.org/10.1137/19M1256865).

# Stable Gabor phase retrieval in Gaussian shift-invariant spaces

Signals in a complex Gaussian shift-invariant space $V_\beta^\infty(\varphi)$ (with step $\beta > 0$) admit an explicit biorthogonal Riesz-basis reconstruction up to global phase from Gaussian spectrogram measurements on the vertical lines $\frac{\beta}{2}\mathbb{Z} \times \mathbb{R}$, with local stability controlled by non-vanishing samples of $|f|$.

Let $\varphi(t) = e^{-\pi t^2}$ (or more generally $\varphi^\sigma(t) = e^{-t^2 / (2\sigma^2)}$ with $\sigma > 0$), let $\beta > 0$, and consider the shift-invariant space

$$
V_\beta^p(\varphi) = \left\{ \sum_{k \in \mathbb{Z}} c_k\,T_{\beta k} \varphi : c = (c_k)_{k \in \mathbb{Z}} \in \ell^p(\mathbb{Z}) \right\}, \qquad p \in [1, \infty].
$$

For each $\omega \in \mathbb{R}$, let $\varphi_\omega(t) = \varphi(t - \omega)\overline{\varphi(t)}$ be the Gaussian tensor product and let $\widetilde{\varphi}_\omega$ denote the canonical dual Riesz-basis generator of $\{T_{\frac{\beta}{2} n} \varphi_\omega : n \in \mathbb{Z}\}$.

1. **Explicit reconstruction on parallel lines (Grohs–Liehr, Theorem 1.1).** For every $f \in V_\beta^\infty(\varphi)$ and every anchor point $p \in \mathbb{R}$ with $f(p) \ne 0$, there exists a unimodular constant $\tau \in \mathbb{T}$ such that for all $\omega \in \mathbb{R}$,

$$
f(p + \omega) = \tau\,C^{-1/2} \sum_{n \in \mathbb{Z}} \left( \int_{\mathbb{R}} \left|V_\varphi f\!\left(\frac{\beta}{2} n, t\right)\right|^2 e^{2\pi i \omega t}\,dt \right) T_{\frac{\beta}{2} n} \widetilde{\varphi}_\omega(p + \omega),
$$

where $C = \sum_{n \in \mathbb{Z}} \left(\int_{\mathbb{R}} |V_\varphi f(\frac{\beta}{2} n, t)|^2\,dt\right) T_{\frac{\beta}{2} n} \widetilde{\varphi}_0(p) = |f(p)|^2 > 0$. In particular, $X = \frac{\beta}{2}\mathbb{Z} \times \mathbb{R}$ is a uniqueness set for Gaussian Gabor phase retrieval on $V_\beta^\infty(\varphi)$.

2. **Local stability (Grohs–Liehr, Theorem 1.2).** Let $\gamma > 0$, $f \in V_\beta^\infty(\varphi)$ and $p_1 < p_2 < \dots < p_J$ ($J \ge 2$) with $|f(p_j)| \ge \gamma$ for all $j$. If $r = \max_{1 \le j \le J-1} (p_{j+1} - p_j)$ and $I = [p_1 - r, p_J + r]$, then for every $g \in V_\beta^\infty(\varphi)$

    $$\min_{\tau \in \mathbb{T}} \|f - \tau g\|_{L^\infty(I)} \lesssim_{\beta, \sigma} (J-1)\, e^{\frac{r^2}{4\sigma^2}}\, \frac{\max\{\|f\|_{L^\infty(I)}^2,\ \|f\|_{L^\infty(I)} + \|g\|_{L^\infty(I)}\}}{\min\{\gamma, \gamma^3\}}\, \bigl\| |V_\varphi f|^2 - |V_\varphi g|^2 \bigr\|_{\frac{\beta}{2}, \infty},$$

    where $\|F\|_{\alpha, \infty} = \sup_{n \in \mathbb{Z}} \|F(\alpha n, \cdot)\|_{L^1(\mathbb{R})}$ and the implicit constant depends only on $\beta$ and $\sigma$. Grohs–Liehr, Theorem 1.3, gives an approximation of $f$ on $[p_1, p_J]$ from finitely many noisy spectrogram samples with an explicit error bound.

## Expansion

1. Prove that the half-step translates of $\varphi_\omega$ form a Riesz basis of their closed $L^2$ span. Give an explicit formula for the canonical dual generator and establish its exponential decay and the resulting bounds on sums of its translates.

2. The half-step membership is for $f_\omega(t)=f(t-\omega)\overline{f(t)}$. The frequency Fourier transform of the spectrogram is a correlation as a function of the window position; it need not belong to that same space. Its half-step samples give the analysis coefficients of $f_\omega$, and biorthogonal synthesis gives the stated lag identity. Justify the extension of synthesis to bounded defining sequences with locally uniform convergence, and use the lag-zero value at a nonzero anchor to normalize the signal reconstruction.

3. Use a global squared-modulus estimate to keep the comparison signal nonzero at the anchors in the small-error case, and handle the complementary large-error case. Bound phase differences between consecutive anchors using the overlap of their local intervals, and propagate a single phase over $[p_1-r,p_J+r]$ with explicit accumulation of the errors.

4. Bound the frequency quadrature error and the errors from truncating the frequency lattice and the half-step spatial sum. Control these errors uniformly for the anchor positions and lags used in the finite-sample reconstruction.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Equivalence of Riesz bases and exact frames](../gabor-frames/riesz-basis-exact-frame-equivalence.md)

## Proof depends on


- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Ambiguity function and symplectic Fourier duality](../time-frequency-representations/ambiguity-function-and-symplectic-fourier-transform.md)
- [Equivalence of Riesz bases and exact frames](../gabor-frames/riesz-basis-exact-frame-equivalence.md)
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md)
- [Biorthogonal recovery of a Gaussian lag product from vertical lines](gaussian-lag-biorthogonal-expansion.md)
- [Local Gabor stability at a single nonzero anchor](gaussian-single-anchor-stability.md)

## Sources

- P. Grohs and L. Liehr, *Stable Gabor phase retrieval in Gaussian shift-invariant spaces via biorthogonality*, Constr. Approx. 59 (2024), 61–111, Theorems 1.1–1.3, [doi:10.1007/s00365-023-09629-1](https://doi.org/10.1007/s00365-023-09629-1).
- P. Grohs and L. Liehr, *Injectivity of Gabor phase retrieval from lattice measurements*, Appl. Comput. Harmon. Anal. 62 (2023), 173–193, [doi:10.1016/j.acha.2022.09.001](https://doi.org/10.1016/j.acha.2022.09.001).

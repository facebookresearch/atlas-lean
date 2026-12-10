# Mesoscopic linear-statistics CLT and scale invariance of log-correlated fluctuations

On every mesoscopic spectral scale $N^{-1} \ll \eta \ll 1$ around a bulk energy $E \in (-2, 2)$, centered smooth linear statistics $\sum_{j=1}^N f\bigl((\lambda_j - E)/\eta\bigr) - N \int f\bigl((x - E)/\eta\bigr) \rho_{\mathrm{sc}}(x)\, dx$ of a Wigner matrix converge to a scale-invariant Gaussian random variable with universal $H^{1/2}(\mathbb{R})$ variance.

Let $H_N$ be an $N \times N$ real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) Wigner matrix with subexponential entry tails, fix a bulk energy $E \in (-2, 2)$, and let $\eta = \eta_N$ be a **mesoscopic scale** satisfying $N^{-1 + \varepsilon} \le \eta_N \le N^{-\varepsilon}$ for some fixed $\varepsilon \in (0, 1/2)$. Let $f \in C_c^\infty(\mathbb{R}, \mathbb{R})$ be a smooth compactly supported test function, and define the mesoscopic linear statistic

$$
X_N(f; E, \eta_N) := \sum_{j=1}^N f\!\left(\frac{\lambda_j - E}{\eta_N}\right) - \mathbb{E}\!\left[\sum_{j=1}^N f\!\left(\frac{\lambda_j - E}{\eta_N}\right)\right].
$$

Then as $N \to \infty$, $X_N(f; E, \eta_N)$ converges in distribution to a centered real Gaussian random variable $\mathcal{N}\bigl(0,\; \sigma_{\mathrm{meso},\beta}^2(f)\bigr)$ whose variance is independent of both the bulk energy $E$ and the mesoscopic scale $\eta_N$:

$$
\sigma_{\mathrm{meso},\beta}^2(f) = \frac{1}{2\beta \pi^2} \int_{\mathbb{R}} \int_{\mathbb{R}} \left(\frac{f(x) - f(y)}{x - y}\right)^2 dx\, dy = \frac{2}{\beta} \int_{\mathbb{R}} |\xi|\, |\widehat{f}(\xi)|^2\, d\xi,
$$

where $\widehat{f}(\xi) := \frac{1}{2\pi}\int_{\mathbb{R}} f(x) e^{-ix\xi}\, dx$ (note the scale invariance of the $H^{1/2}(\mathbb{R})$ seminorm under $f(\cdot) \mapsto f(\cdot / \eta)$). Moreover, linear statistics localized at widely separated mesoscopic scales ($\eta_1 / \eta_2 \to 0$) are asymptotically independent, explaining why $\log|\det(H_N - E I)|$ decomposes across $\log N$ asymptotically independent logarithmic scales with total variance $\frac{1}{\beta}\log N$.

## Depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Proof depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)

## Sources

- A. Boutet de Monvel and A. Khorunzhy, *Asymptotic distribution of smoothed eigenvalue density. II. Wigner random matrices*, Random Oper. Stoch. Equ. 7 (1999), no. 2, 149–168, [DOI](https://doi.org/10.1515/rose.1999.7.2.149).
- Y. He and A. Knowles, *Mesoscopic eigenvalue statistics of Wigner matrices*, Ann. Appl. Probab. 27 (2017), no. 3, 1510–1550, [DOI](https://doi.org/10.1214/16-AAP1237), Section 2, Theorem 2.7.
- P. Bourgade, K. Mody, and M. Pain, *Optimal local law and central limit theorem for $\beta$-ensembles*, Comm. Math. Phys. 390 (2022), no. 3, 1017–1079, [DOI](https://doi.org/10.1007/s00220-022-04311-2), Theorem 1.2.

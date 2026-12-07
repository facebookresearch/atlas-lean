# Maximum of the characteristic polynomial and optimal rigidity of Wigner matrices

For real symmetric ($\beta = 1$) and complex Hermitian ($\beta = 2$) Wigner matrices with subexponential tails, the bulk maximum of the centered log-characteristic polynomial satisfies $\sup_{|E| < 2 - \kappa} \operatorname{Re} L_N(E) / (\sqrt{2/\beta}\log N) \to 1$ in probability, yielding optimal bulk eigenvalue rigidity up to the exact multiplicative constant.

Let $H_N$ be an $N \times N$ real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) Wigner matrix ($N \ge 3$) with independent upper-triangular entries of mean $0$, off-diagonal variance $N^{-1}$ (for $\beta = 2$, with $\operatorname{Re} H_{ij}$ and $\operatorname{Im} H_{ij}$ independent of equal variance $\frac{1}{2N}$), diagonal variance $C N^{-1}$, and uniform subexponential tails $\mathbb{P}(|\sqrt{N}\, H_{ij}| > x) \le c^{-1} e^{-x^c}$. Let $L_N(E) = \sum_{j=1}^N \log(E - \lambda_j) - N \int_{-2}^2 \log(E - x) \rho_{\mathrm{sc}}(x)\, dx$ be its centered log-characteristic polynomial, and let $\gamma_k$ be the midpoint semicircle quantiles ($\int_{-2}^{\gamma_k} \rho_{\mathrm{sc}}(x)\, dx = (k - \frac{1}{2})/N$).

1. **Leading-order FHK maximum (real and imaginary parts):** For every $\kappa \in (0, 2)$ and $\varepsilon > 0$, as $N \to \infty$,

    $$
    \mathbb{P}\!\left(\sup_{|E| < 2 - \kappa} \frac{\operatorname{Re} L_N(E)}{\sqrt{2/\beta}\, \log N} \in [1 - \varepsilon, 1 + \varepsilon]\right) = 1 - o(1), \qquad \mathbb{P}\!\left(\sup_{|E| < 2 - \kappa} \frac{\operatorname{Im} L_N(E)}{\sqrt{2/\beta}\, \log N} \in [1 - \varepsilon, 1 + \varepsilon]\right) = 1 - o(1).
    $$

    (For GUE, $\beta = 2$, the leading-order real-part law of large numbers $\max_{|E| < 2 - \kappa} \operatorname{Re} L_N(E) / \log N \to 1$ was first proved by Lambert and Paquette.)

2. **Sharp constant optimal bulk rigidity:** For every $\delta \in (0, 1/2)$ and $\varepsilon > 0$,

    $$
    \mathbb{P}\!\left(\max_{\delta N \le k \le (1 - \delta) N} \frac{\pi}{\sqrt{2/\beta}} \cdot \frac{\rho_{\mathrm{sc}}(\gamma_k)\, N\, |\lambda_k - \gamma_k|}{\log N} \in [1 - \varepsilon, 1 + \varepsilon]\right) = 1 - o(1),
    $$

    pinning down the exact leading constant $\frac{\sqrt{2/\beta}}{\pi \rho_{\mathrm{sc}}(\gamma_k)} \frac{\log N}{N}$ of the maximal bulk eigenvalue fluctuation.

3. **Gaussian-divisible tightness coupling:** If $H_N \stackrel{d}{=} \sqrt{1 - c_0^2}\, W_N + c_0\, G_N$ ($c_0 \in (0, 1)$ fixed) is a Gaussian-divisible real symmetric ($\beta = 1$) Wigner matrix, then for every $\kappa \in (0, 2)$ there exists a coupling between $H_N$ and a GOE matrix $\widetilde{G}_N$ such that $\bigl(\sup_{|E| < 2 - \kappa} \operatorname{Re} L_N^{H_N}(E) - \sup_{|E| < 2 - \kappa} \operatorname{Re} L_N^{\widetilde{G}_N}(E)\bigr)_{N \ge 3}$ is tight (with the natural Hermitian analogue noted in Bourgade–Lopatto–Zeitouni after Corollary 1.5).

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Hermitian Wigner and beta-ensemble log-characteristic polynomials as log-correlated fields](gue-and-wigner-log-characteristic-polynomial-log-correlated-limit.md)
- [Fyodorov–Hiary–Keating maximum conjecture for characteristic polynomials](fyodorov-hiary-keating-maximum-conjecture.md)

## Proof depends on

- [Hermitian Wigner and beta-ensemble log-characteristic polynomials as log-correlated fields](gue-and-wigner-log-characteristic-polynomial-log-correlated-limit.md)
- [Modified second-moment and ballot-barrier method for log-correlated maxima](modified-second-moment-barrier-method-for-extrema.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Hydrodynamic limit of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-hydrodynamic-limit-and-free-convolution.md)

## Expansion

Decompose the Bourgade–Lopatto–Zeitouni proof into four modular stages following *Geom. Funct. Anal.* 35 (2025):

1. **Log-gas maximum and high moments:** prove optimal exponential moment estimates for mesoscopic linear statistics of general $\beta$-ensembles via loop equations and transport maps, establishing the first-order maximum for GOE/GUE and general $\beta$-ensembles.
2. **Dyson Brownian motion relaxation for $\log|\det|$:** couple the Wigner matrix flow $H_t$ with a GOE/GUE flow and extend homogenization from local gaps to the nonlocal observable $\operatorname{Re} L_N(E)$ via short-range cutoffs and contour integration of resolvent differences.
3. **Four-moment matching for log-determinants:** construct a Gaussian-divisible matrix matching the first four moments of $H_N$ and compare high moments of regularized $\operatorname{Re} L_N(E + i\eta)$ down to $\eta \sim N^{-1}$ by Lindeberg swapping and cumulant expansion.
4. **Extraction of sharp bulk rigidity:** pass from $\sup_{|E| < 2 - \kappa} |\operatorname{Im} L_N(E)| = \pi \sup |\#\{\lambda_j > E\} - N \sigma((E, \infty))|$ to the exact constant optimal bulk rigidity bound $\max |\rho_{\mathrm{sc}}(\gamma_k) N (\lambda_k - \gamma_k)| / \log N \to \sqrt{2/\beta} / \pi$.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), no. 1, 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Section 1.2, Theorem 1.2, Theorem 1.4, and Theorem 1.8.
- G. Lambert and E. Paquette, *The law of large numbers for the maximum of almost Gaussian log-correlated fields coming from random matrices*, Probab. Theory Related Fields 173 (2019), no. 1–2, 157–209, [DOI](https://doi.org/10.1007/s00440-018-0832-2), Theorem 1.1 (for GUE).

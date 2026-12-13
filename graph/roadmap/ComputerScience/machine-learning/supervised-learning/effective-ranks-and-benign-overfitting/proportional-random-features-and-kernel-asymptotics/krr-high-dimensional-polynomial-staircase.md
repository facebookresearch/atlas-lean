# Polynomial-degree staircase for high-dimensional kernel ridge regression

For rotationally invariant kernels on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ in the polynomial sample-size scaling $d^{\ell + \delta} \le n \le d^{\ell + 1 - \delta}$, kernel ridge regression learns precisely the degree-$\le \ell$ spherical-harmonic projection of the target and incurs $\|P_{>\ell} f_d\|_{L^2}^2$ as asymptotic excess risk.

Let $\ell \ge 0$ be an integer, let $\delta \in (0, 1/2)$, and suppose $d^{\ell + \delta} \le n \le d^{\ell + 1 - \delta}$ as $d \to \infty$. Consider i.i.d. uniform covariates $x_1, \dots, x_n \sim \mathrm{Unif}(\mathbb{S}^{d-1}(\sqrt{d}))$, noisy responses $y_i = f_d(x_i) + \varepsilon_i$ with $\varepsilon_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \tau^2)$, and an inner-product kernel $k_d(x, x') = h_d(\langle x, x' \rangle / d)$ satisfying Ghorbani–Mei–Misiakiewicz–Montanari's spectral nondegeneracy assumptions for degrees $0 \le k \le \ell$ (with $f_d$ centered when the kernel has mean zero). Let $\hat{f}_{\mathrm{KRR}}$ be the kernel ridge regression estimator with ridge parameter $\lambda \in (0, \lambda^*)$ below the threshold $\lambda^*$ of Theorem 4 (Ghorbani et al. 2021).

Let $P_{\le \ell}$ and $P_{>\ell}$ denote the orthogonal projections in $L^2(\mathbb{S}^{d-1}(\sqrt{d}))$ onto spherical harmonics of degree at most $\ell$ and strictly greater than $\ell$, respectively. Then for any target sequence $f_d \in L^2(\mathbb{S}^{d-1}(\sqrt{d}))$ satisfying Theorem 4 of Ghorbani et al.,
for every $\varepsilon > 0$, with probability tending to one, $\bigl|\mathbb{E}_x[(f_d(x) - \hat{f}_{\mathrm{KRR}}(x))^2] - \|P_{>\ell} f_d\|_{L^2}^2\bigr| \le \varepsilon (\|f_d\|_{L^2}^2 + \tau^2)$.

Complementarily, Ghorbani et al. Theorem 3 shows that whenever $n \le d^{\ell + 1 - \delta_d}$ with $\delta_d^2 \log d \to \infty$, no estimator in the data-spanned RKHS subspace $\operatorname{span}\{\,k_d(x_i, \cdot)\,\}$ can beat $\|P_{>\ell} f_d\|_{L^2}^2 - \varepsilon \|f_d\|_{L^2} \|P_{>\ell} f_d\|_{L^2}$ for every $\varepsilon > 0$, with probability tending to one.

## Depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Expansion

Task brief. To formalize this statement, define for an inner-product kernel on $\mathbb{S}^{d-1}(\sqrt{d})$ the kernel ridge regression estimator $\hat{f}_{\mathrm{KRR}}$ and its test error $\mathbb{E}_x[(f_d(x) - \hat{f}_{\mathrm{KRR}}(x))^2]$, the projections $P_{\le \ell}$ and $P_{>\ell}$ onto spherical harmonics, and the kernel and ridge conditions of Ghorbani et al. (the spectral nondegeneracy assumptions and the threshold $\lambda^*$), and read \"with probability tending to one\" along the sequence in $d$. Sources to read: Ghorbani, Mei, Misiakiewicz and Montanari (2021), Theorems 3 and 4 and the assumptions they use; Mei, Misiakiewicz and Montanari (2022), Theorem 2, for the random-features analogue.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz, and A. Montanari, *Linearized two-layers neural networks in high dimension*, The Annals of Statistics 49(2) (2021), 1029–1054, Theorem 3 and Theorem 4. <https://doi.org/10.1214/20-AOS1990>
- S. Mei, T. Misiakiewicz, and A. Montanari, *Generalization error of random feature and kernel methods: hypercontractivity and kernel matrix concentration*, Applied and Computational Harmonic Analysis 59 (2022), 3–84, Theorem 2 (random-features analogue). <https://doi.org/10.1016/j.acha.2021.12.003>

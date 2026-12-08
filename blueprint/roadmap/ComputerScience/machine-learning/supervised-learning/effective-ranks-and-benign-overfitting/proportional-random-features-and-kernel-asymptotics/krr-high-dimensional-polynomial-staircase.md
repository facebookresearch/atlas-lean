# Polynomial-degree staircase for high-dimensional kernel ridge regression

For rotationally invariant kernels on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ in the polynomial sample-size scaling $d^{\ell + \delta} \le n \le d^{\ell + 1 - \delta}$, kernel ridge regression learns precisely the degree-$\le \ell$ spherical-harmonic projection of the target and incurs $\|P_{>\ell} f_d\|_{L^2}^2$ as asymptotic excess risk.

Let $\ell \ge 0$ be an integer, let $\delta \in (0, 1/2)$, and suppose $d^{\ell + \delta} \le n \le d^{\ell + 1 - \delta}$ as $d \to \infty$. Consider i.i.d. uniform covariates $x_1, \dots, x_n \sim \mathrm{Unif}(\mathbb{S}^{d-1}(\sqrt{d}))$, noisy responses $y_i = f_d(x_i) + \varepsilon_i$ with $\varepsilon_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, \tau^2)$, and an inner-product kernel $k_d(x, x') = h_d(\langle x, x' \rangle / d)$ satisfying Ghorbani–Mei–Misiakiewicz–Montanari's spectral nondegeneracy assumptions for degrees $0 \le k \le \ell$ (with $f_d$ centered when the kernel has mean zero). Let $\hat{f}_{\mathrm{KRR}}$ be the kernel ridge regression estimator with ridge parameter $\lambda \in (0, \lambda^*)$ below the threshold $\lambda^*$ of Theorem 4 (Ghorbani et al. 2021).

Let $P_{\le \ell}$ and $P_{>\ell}$ denote the orthogonal projections in $L^2(\mathbb{S}^{d-1}(\sqrt{d}))$ onto spherical harmonics of degree at most $\ell$ and strictly greater than $\ell$, respectively. Then for any target sequence $f_d \in L^2(\mathbb{S}^{d-1}(\sqrt{d}))$ satisfying Theorem 4 of Ghorbani et al. (and Mei–Misiakiewicz–Montanari Theorems 1–2),

$$
\Bigl|\mathbb{E}_x\bigl[(f_d(x) - \hat{f}_{\mathrm{KRR}}(x))^2\bigr] - \|P_{>\ell} f_d\|_{L^2}^2\Bigr| \xrightarrow{\mathbb{P}} 0 \qquad \text{as } d \to \infty.
$$

Complementarily, Ghorbani et al. Theorem 3 shows that whenever $n \le d^{\ell + 1 - \delta_d}$ with $\delta_d^2 \log d \to \infty$, no estimator in the data-spanned RKHS subspace $\operatorname{span}\{\,k_d(x_i, \cdot)\,\}$ can beat $\|P_{>\ell} f_d\|_{L^2}^2 - o_p(1)$.

## Depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Expansion

A complete expansion develops the proof of Ghorbani, Mei, Misiakiewicz, and Montanari (2021) Theorem 4 and Mei, Misiakiewicz, and Montanari (2022) Theorems 1–2:

1. **Block decomposition of the empirical kernel matrix.** Split $K = K_{\le \ell} + K_{>\ell}$ using the Gegenbauer/spherical-harmonic expansion of $h_d(\langle x_i, x_j \rangle / d)$ into low-degree ($k \le \ell$) and high-degree ($k > \ell$) eigenmodes.
2. **Concentration of low-degree features and high-degree tail.** Use hypercontractivity of spherical harmonics to prove $\frac{1}{n} \Phi_{\le \ell}^\top \Phi_{\le \ell} \to I_{B(d, \ell)}$ in operator norm (since $n \gg d^\ell$) and $K_{>\ell} \to \kappa_{>\ell} I_n$ in operator norm (since $n \ll d^{\ell+1}$).
3. **Bias–variance evaluation.** Substitute both approximations into the KRR closed form to show $P_{\le \ell} \hat{f}_{\mathrm{KRR}} \to P_{\le \ell} f_d$ while $P_{>\ell} \hat{f}_{\mathrm{KRR}} \to 0$ in $L^2$.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz, and A. Montanari, *Linearized two-layers neural networks in high dimension*, The Annals of Statistics 49(2) (2021), 1029–1054, Theorem 3 and Theorem 4. <https://doi.org/10.1214/20-AOS1990>
- S. Mei, T. Misiakiewicz, and A. Montanari, *Generalization error of random feature and kernel methods: hypercontractivity and kernel matrix concentration*, Applied and Computational Harmonic Analysis 59 (2022), 3–84, Theorem 1 and Theorem 2. <https://doi.org/10.1016/j.acha.2021.12.003>

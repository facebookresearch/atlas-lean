# FNO discretization invariance and pseudo-spectral approximation

A finite-width Fourier Neural Operator with linear lifting and projection and globally Lipschitz $C^m$ activation ($m > s > d/2$) can be approximated uniformly on bounded $H^s(\mathbb{T}^d)$ balls to any accuracy $\varepsilon > 0$ by a discrete pseudo-spectral $\Psi$-FNO on a sufficiently fine grid, and general neural operators are discretization-invariant on spaces embedded in $C(\overline{D})$.

Let $d, d_a, d_u \ge 1$, let $s > d/2$, and let $\sigma \in C^m(\mathbb{R})$ be globally Lipschitz continuous with $m > s$.

**(1) Uniform approximation of FNOs by discrete $\Psi$-FNOs (Kovachki–Lanthaler–Mishra 2021, Theorem 14).** Let $\mathcal{N}$ be a continuous Fourier Neural Operator of finite width from $H^s(\mathbb{T}^d; \mathbb{R}^{d_a})$ to $L^2(\mathbb{T}^d; \mathbb{R}^{d_u})$ of the form $Q \circ \mathcal{L}_L \circ \dots \circ \mathcal{L}_1 \circ R$ with linear pointwise lifting $R \in \mathbb{R}^{d_v \times d_a}$, linear pointwise projection $Q \in \mathbb{R}^{d_u \times d_v}$, and layer biases $b_\ell \in L^2(\mathbb{T}^d; \mathbb{R}^{d_v})$ (Kovachki–Lanthaler–Mishra 2021, Section 2.2, equations (1)–(2), and Section 2.3, equation (6)). Then for every radius $B > 0$ and every $\varepsilon > 0$, there exist a grid size $N \in \mathbb{N}$ and a discrete pseudo-spectral $\Psi$-FNO $\mathcal{N}^*$ from $L_N^2(\mathbb{T}^d; \mathbb{R}^{d_a})$ to $L_N^2(\mathbb{T}^d; \mathbb{R}^{d_u})$ such that

$$
\sup_{\|a\|_{H^s(\mathbb{T}^d)} \le B} \bigl\| \mathcal{N}(a) - \mathcal{N}^*(a) \bigr\|_{L^2(\mathbb{T}^d; \mathbb{R}^{d_u})} \le \varepsilon.
$$

**(2) Discretization invariance of neural operators (Kovachki et al. 2023, Theorem 8).** Let $D \subset \mathbb{R}^d$ and $D' \subset \mathbb{R}^{d'}$ be domains, let $\mathcal{A}$ and $\mathcal{U}$ be real-valued Banach function spaces on $D$ and $D'$ continuously embedded in $C(\overline{D})$ and $C(\overline{D'})$ respectively, and let $\sigma_1, \sigma_2, \sigma_3 \in C(\mathbb{R})$. Then for every $n \in \mathbb{N}$, the class of neural operators $\mathrm{NO}_n(\sigma_1, \sigma_2, \sigma_3; D, D')$ viewed as maps from $\mathcal{A}$ to $\mathcal{U}$ is discretization-invariant.

## Depends on

- [Fourier Neural Operator (FNO) architecture](fourier-neural-operator-architecture.md)
- [Poisson summation formula for functions with power decay](../../../harmonic-analysis/fourier-series/poisson-summation-formula.md)

## Proof depends on

- [Fourier Neural Operator (FNO) architecture](fourier-neural-operator-architecture.md)
- [Poisson summation formula for functions with power decay](../../../harmonic-analysis/fourier-series/poisson-summation-formula.md)

## Sources

- [N. Kovachki, S. Lanthaler and S. Mishra, *On Universal Approximation and Error Bounds for Fourier Neural Operators*, J. Mach. Learn. Res. 22(290) (2021), 1–76](https://jmlr.org/papers/v22/21-0806.html), Section 2.2 (equations (1)–(2)), Section 2.3 (equation (6)), Section 2.5 (Theorem 14), and Appendix D.5.
- [N. Kovachki, Z. Li, B. Liu, K. Azizzadenesheli, K. Bhattacharya, A. Stuart and A. Anandkumar, *Neural Operator: Learning Maps Between Function Spaces With Applications to PDEs*, J. Mach. Learn. Res. 24(89) (2023), 1–97](https://jmlr.org/papers/v24/21-1524.html), Section 9.2, Theorem 8.

# Asymptotic spectrum of nonlinear random-feature Gram matrices

In the proportional limit $n, N, d \to \infty$ with $N/d \to \psi_1$ and $n/d \to \psi_2$, the empirical spectral distribution of the nonlinear random-feature Gram matrix $\frac{1}{n} Z^\top Z$ converges weakly to the deterministic spectral law of the Gaussian linearized surrogate $\frac{1}{n} (Z^{\mathrm{lin}})^\top Z^{\mathrm{lin}}$.

Let $X \in \mathbb{R}^{n \times d}$ and $\Theta \in \mathbb{R}^{N \times d}$ have independent mean-$0$, variance-$1$ entries that are i.i.d. standard Gaussian (Pennington–Worah Theorem 1) or i.i.d. sub-Gaussian obeying Benigni–Péché Equations (2.2)–(2.3), and let $\sigma : \mathbb{R} \to \mathbb{R}$ be a real-analytic centered activation obeying zero Gaussian mean (Equation (2.4)) and the derivative bound $\sup_{x \in [-A, A]} |\sigma^{(k)}(x)| \le C_\sigma A^{c_\sigma k}$ for $A > A_0$ and all $k \in \mathbb{N}$ (Equation (2.5)), with parameters $\mu_1 = \mathbb{E}[G\sigma(G)]$ and $\mu_*^2 = \mathbb{E}[\sigma(G)^2] - \mu_1^2 > 0$. Form $Z_{ij} = \sigma(\langle x_i, \theta_j \rangle / \sqrt{d})$.

In the proportional limit $N/d \to \psi_1 \in (0, \infty)$ and $n/d \to \psi_2 \in (0, \infty)$, the Stieltjes transform $m_n(z) = \frac{1}{N} \operatorname{Tr}\bigl((\frac{1}{n} Z^\top Z - z I_N)^{-1}\bigr)$ converges in probability for every $z \in \mathbb{C}_+$ to the deterministic Stieltjes transform $m(z)$ solving Pennington–Worah's quartic self-consistent equation (Benigni–Péché Theorems 2.2–2.3), which as shown by Péché (Theorem 1.4; Benigni–Péché Remark 2.4) is the Stieltjes transform of the limiting spectral distribution of the linear-plus-noise matrix $\frac{1}{n} (\mu_1 d^{-1/2} X \Theta^\top + \mu_* W)^\top (\mu_1 d^{-1/2} X \Theta^\top + \mu_* W)$.

## Depends on

- [Gaussian linearized random-feature model](gaussian-linearized-feature-model.md)
- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Expansion

A complete expansion develops the nonlinear random-matrix spectral proof of Pennington–Worah (2017) and Benigni–Péché (2021):

1. **Moment / cumulant expansion of nonlinear entries.** Expand $\operatorname{Tr}((\frac{1}{n} Z^\top Z)^k)$ using the Hermite expansion of $\sigma(\langle x_i, \theta_j \rangle / \sqrt{d})$ under Gaussian or sub-Gaussian entries.
2. **Vanishing of degree-$\ge 2$ cross-correlations.** Show that off-diagonal cumulants of order $\ge 2$ between distinct pairs $(i, j)$ contribute $o_d(1)$ to normalized traces while diagonal variances sum to $\mu_*^2$, matching the independent Gaussian noise matrix $\mu_* W$.
3. **Self-consistent Stieltjes equation.** Deduce the deterministic limiting Stieltjes transform and conclude weak convergence of the empirical spectral distribution via the Stieltjes convergence criterion.

## Sources

- J. Pennington and P. Worah, *Nonlinear random matrix theory for deep learning*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2637–2646, Theorem 1. <https://proceedings.neurips.cc/paper_files/paper/2017/hash/0f3d014eead934bbdbacb62a01dc4831-Abstract.html>
- L. Benigni and S. Péché, *Eigenvalue distribution of some nonlinear models of random matrices*, Electronic Journal of Probability 26 (2021), Paper no. 150, 1–37 (arXiv:1904.03090v3, Equations (2.2)–(2.5), Theorems 2.2–2.3, and Remark 2.4). <https://doi.org/10.1214/21-EJP699>
- S. Péché, *A note on the Pennington–Worah distribution*, Electronic Communications in Probability 24 (2019), Paper no. 66, 1–7, Theorem 1.4. <https://doi.org/10.1214/19-ECP262>

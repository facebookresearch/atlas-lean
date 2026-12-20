# Random-features ridge regression model in the proportional regime

Random-features ridge regression fits a linear readout $\sum_{j=1}^N a_j \sigma(\langle x, \theta_j \rangle / \sqrt{d})$ over $N$ random nonlinear features from $n$ spherical covariates in dimension $d$, scaled in the proportional asymptotic regime $N/d \to \psi_1$ and $n/d \to \psi_2$.

Let $n, N, d \ge 1$ be integers, let $x_1, \dots, x_n$ be i.i.d. uniform covariates on the sphere $\mathbb{S}^{d-1}(\sqrt{d})$ stacked as rows of $X \in \mathbb{R}^{n \times d}$, and let $\theta_1, \dots, \theta_N$ be independent i.i.d. uniform weight vectors on $\mathbb{S}^{d-1}(\sqrt{d})$ stacked as rows of $\Theta \in \mathbb{R}^{N \times d}$. Given a measurable activation $\sigma : \mathbb{R} \to \mathbb{R}$, define the normalized feature matrix $Z \in \mathbb{R}^{n \times N}$ by $Z_{ij} = \sigma(\langle x_i, \theta_j \rangle / \sqrt{d}) / \sqrt{d}$.

Given noisy responses $y_i = f_d(x_i) + \varepsilon_i$ with $\mathbb{E}[\varepsilon_i] = 0$, $\operatorname{Var}(\varepsilon_i) = \tau^2$, and ridge parameter $\lambda > 0$, the **random-features ridge estimator** is $\hat{f}_{\mathrm{RF}}(x) = \sum_{j=1}^N \hat{a}_j \sigma(\langle x, \theta_j \rangle / \sqrt{d})$, where (Mei–Montanari Section 1, Equations (1)–(2))

$$
\hat{a} = \arg\min_{a \in \mathbb{R}^N} \left\{\frac{1}{n} \sum_{i=1}^n \left(y_i - \sum_{j=1}^N a_j \, \sigma\left(\frac{\langle x_i, \theta_j \rangle}{\sqrt{d}}\right)\right)^2 + \frac{N \lambda}{d} \|a\|_2^2\right\}.
$$

The **proportional asymptotic regime** takes $n, N, d \to \infty$ with $N / d \to \psi_1 \in (0, \infty)$ and $n / d \to \psi_2 \in (0, \infty)$.

## Expansion

Statement prerequisites:

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

Proof prerequisites:

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 1, Equations (1)–(2). <https://doi.org/10.1002/cpa.22008>

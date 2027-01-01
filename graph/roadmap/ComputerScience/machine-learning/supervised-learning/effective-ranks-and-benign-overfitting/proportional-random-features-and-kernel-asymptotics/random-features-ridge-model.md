# Random-features ridge regression model in the proportional regime

The estimator is a deterministic fit for given covariates, feature weights and responses.

Let $n,N,d\ge 1$ be integers. The rows $x_1,\ldots,x_n$ of $X\in\mathbb R^{n\times d}$ and $\theta_1,\ldots,\theta_N$ of $\Theta\in\mathbb R^{N\times d}$ lie on the sphere $\mathbb S^{d-1}(\sqrt d)$. Given a measurable activation $\sigma : \mathbb{R} \to \mathbb{R}$, define the normalized feature matrix $Z \in \mathbb{R}^{n \times N}$ by $Z_{ij} = \sigma(\langle x_i, \theta_j \rangle / \sqrt{d}) / \sqrt{d}$.

Given arbitrary responses $y\in\mathbb R^n$ and ridge parameter $\lambda > 0$, the **random-features ridge estimator** is $\hat{f}_{\mathrm{RF}}(x) = \sum_{j=1}^N \hat{a}_j \sigma(\langle x, \theta_j \rangle / \sqrt{d})$, where (Mei–Montanari Section 1, Equations (1)–(2))

$$
\hat{a} = \arg\min_{a \in \mathbb{R}^N} \left\{\frac{1}{n} \sum_{i=1}^n \left(y_i - \sum_{j=1}^N a_j \, \sigma\left(\frac{\langle x_i, \theta_j \rangle}{\sqrt{d}}\right)\right)^2 + \frac{N \lambda}{d} \|a\|_2^2\right\}.
$$

**Background.** In the random sampling model the covariates and feature weights are independent uniform draws on that sphere, and $y_i=f_d(x_i)+\varepsilon_i$ with $\mathbb E[\varepsilon_i]=0$ and $\operatorname{Var}(\varepsilon_i)=\tau^2$. The **proportional asymptotic regime** takes $n, N, d \to \infty$ with $N / d \to \psi_1 \in (0, \infty)$ and $n / d \to \psi_2 \in (0, \infty)$. Neither these sampling assumptions nor a dimension limit is required to define the estimator.

## Expansion

Statement prerequisites:

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

Proof prerequisites:

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 1, Equations (1)–(2). <https://doi.org/10.1002/cpa.22008>

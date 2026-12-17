# Anisotropic deterministic equivalent for proportional-limit ridge regression

For linear ridge regression with general population covariance $\Sigma$ whose empirical spectral distribution converges to $H$ in the proportional limit $p / n \to \gamma \in (0, \infty)$, the asymptotic prediction risk is given explicitly by the Silverstein companion Stieltjes transform $v(-\lambda)$ and its derivative.

Let $n, p \to \infty$ with $p / n \to \gamma \in (0, \infty)$, let covariates $x_i = \Sigma_p^{1/2} z_i$ where $z_i$ has i.i.d. mean-zero unit-variance entries with uniformly bounded $12$-th moments (Dobriban–Wager Theorem 2.1), and suppose $\|\Sigma_p\|_{\mathrm{op}} \le C$ for all $p$ and the spectral distribution of $\Sigma_p$ converges weakly to a probability measure $H$ on $[0, \infty)$. Let $y_i = \langle x_i, \beta^* \rangle + \varepsilon_i$ with independent centered noise of variance one, independent of the other random quantities, and suppose $\beta^*$ is random with $\mathbb{E}[\beta^*] = 0$ and $\operatorname{Var}(\beta^*) = (\alpha^2 / p) I_p$ ($\alpha > 0$). Denote by $r_\lambda(X) = \mathbb{E}[(y - \langle x, \hat{\beta}_\lambda \rangle)^2 \mid X]$ the predictive risk at an independent test pair $(x, y)$.

For any fixed ridge parameter $\lambda > 0$, let $v(-\lambda) > 0$ be the unique positive solution of the **Silverstein fixed-point equation**

$$
\frac{1}{v(-\lambda)} = \lambda + \gamma \int \frac{s}{1 + s \, v(-\lambda)} \, dH(s),
$$

and let $v'(-\lambda)$ be the derivative $v'(z)$ at $z = -\lambda$. Then (Dobriban–Wager Theorem 2.1) for any $\lambda > 0$ the predictive risk of $\hat{\beta}_\lambda = (\frac{1}{n} X^\top X + \lambda I_p)^{-1} \frac{1}{n} X^\top y$ converges almost surely to

$$
R_\lambda(H, \alpha^2, \gamma) = \frac{1}{\lambda v(-\lambda)} \left\{ 1 + \left( \frac{\lambda \alpha^2}{\gamma} - 1 \right) \left( 1 - \frac{\lambda v'(-\lambda)}{v(-\lambda)} \right) \right\},
$$

the choice $\lambda^* = \gamma / \alpha^2$ minimizes $R_\lambda$, and $R_{\lambda^*} = 1 / (\lambda^* v(-\lambda^*))$. Corresponding non-isotropic deterministic equivalents for ridgeless interpolation ($\gamma > 1$) and small-ridge regression ($\lambda > n^{-2/3 + 1/M}$) are established by Hastie, Montanari, Rosset, and Tibshirani (Theorems 2–3 and Theorems 5–6).

## Depends on

- [Proportional-asymptotic double descent for isotropic ridgeless regression](../double-descent-and-overparameterized-regression/asymptotic-double-descent-isotropic-linear.md)
- [Optimal ridge regularization eliminates the isotropic double-descent peak](../double-descent-and-overparameterized-regression/optimal-ridge-beats-ridgeless-isotropically.md)
- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](../double-descent-and-overparameterized-regression/finite-sample-bias-variance-of-ridgeless-regression.md)

## Expansion

- Define, for the ridge estimator $\hat w_\lambda=(X^\top X+\lambda nI_p)^{-1}X^\top y$ and an independent test pair $(x,y)$ from the same model, the predictive risk $r_\lambda(X)=\mathbb E[(y-x\cdot\hat w_\lambda)^2\mid X]$, and write $\hat\Sigma=n^{-1}X^\top X$ and $\gamma_p=p/n$ (Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 2).
- Prove that $r_\lambda(X)=1+\gamma_p\frac1p\operatorname{tr}\bigl(\Sigma(\hat\Sigma+\lambda I_p)^{-1}\bigr)+(\lambda\alpha^2-\gamma_p)\,\lambda\frac1p\operatorname{tr}\bigl(\Sigma(\hat\Sigma+\lambda I_p)^{-2}\bigr)$ (Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).
- Prove that for every $\lambda>0$, $\frac1p\operatorname{tr}\bigl(\Sigma(\hat\Sigma+\lambda I_p)^{-1}\bigr)\to\kappa(\lambda)=\frac1\gamma\bigl(\frac1{\lambda v(-\lambda)}-1\bigr)$ almost surely (used without proof in Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 1.4, equation (5), citing Ledoit and Péché, 2011).
- Prove that if $\|\Sigma\|_{\mathrm{op}}\le C$ for all $p$, then for every $\lambda>0$, $\frac1p\operatorname{tr}\bigl(\Sigma(\hat\Sigma+\lambda I_p)^{-2}\bigr)\to-\kappa'(\lambda)=\frac{v(-\lambda)-\lambda v'(-\lambda)}{\gamma(\lambda v(-\lambda))^2}$ almost surely (stated without proof in Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).
- Prove that, with $v=v(-\lambda)$ and $v'=v'(-\lambda)$, $1+\gamma\kappa(\lambda)+(\lambda\alpha^2-\gamma)\lambda(-\kappa'(\lambda))=\frac1{\lambda v}\bigl\{1+\bigl(\frac{\lambda\alpha^2}\gamma-1\bigr)\bigl(1-\frac{\lambda v'}v\bigr)\bigr\}$ (Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).
- Prove that for every $\lambda_0>0$ there is a constant $K$ such that $k_p(\lambda,X)=\frac1p\operatorname{tr}\bigl(\Sigma(\hat\Sigma+\lambda I_p)^{-1}\bigr)$ satisfies $|\partial_\lambda k_p(\lambda,X)|\le K$ for all $p$ and all $\lambda\ge\lambda_0$ (stated without proof in Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).
- Prove that the limit $R_\lambda$ of $r_\lambda(X)$ is the same when the observations are Gaussian (stated without proof in Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).
- Prove that for Gaussian observations the finite-sample Bayes-optimal ridge parameter is $\lambda_p^*=\gamma_p\alpha^{-2}$ (stated without proof in Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).
- Prove that if $f_n\colon\mathcal I\to\mathcal I$ is an equicontinuous family on an interval $\mathcal I$ converging pointwise to a continuous $f$, and $y_n$ minimizes $f_n$ on $\mathcal I$ with $y_n\to y$, then $y$ minimizes $f$ (Dobriban and Wager, 2015, arXiv:1507.03003v2, Lemma 6.1).
- Prove that the functions $\lambda\mapsto r_\lambda(X)$, for $p\ge1$, form an equicontinuous family on $\lambda\ge0$ (stated without proof in Dobriban and Wager, 2015, arXiv:1507.03003v2, Section 6.1).

A complete expansion proves Theorem 2.1 of Dobriban and Wager (2018) and Theorems 2–3 / 5–6 of Hastie, Montanari, Rosset, and Tibshirani (2022) in three steps:

1. **Silverstein companion Stieltjes limit.** Establish almost sure convergence of the empirical spectral distribution of $\frac{1}{n} X^\top X$ to the deformed Marchenko–Pastur law characterized by the Silverstein fixed-point equation for $v(z)$.
3. **Anisotropic ridgeless extension.** Establish the $\gamma > 1$ minimum-norm ridgeless limit via Hastie–Montanari–Rosset–Tibshirani Theorems 2–3 and small-ridge equivalents via Theorems 5–6.

## Sources

- E. Dobriban and S. Wager, *High-dimensional asymptotics of prediction: ridge regression and classification*, The Annals of Statistics 46(1) (2018), 247–279, Theorem 2.1 (part 2). <https://doi.org/10.1214/17-AOS1549>
- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Theorems 2–3 and Theorems 5–6. <https://doi.org/10.1214/21-AOS2133>
- arXiv:1507.03003v2 (2015), read; published as E. Dobriban and S. Wager, *The Annals of Statistics* 46(1) (2018), 247–279.

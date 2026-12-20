# Staiger–Stock weak-instrument local-to-zero asymptotics and 2SLS inconsistency

When first-stage instrument coefficients shrink at rate $\Pi_n = C / \sqrt{n}$, the 2SLS estimator is inconsistent and converges in distribution to a non-Gaussian ratio of quadratic forms in correlated normal vectors, symmetric about the OLS probability-limit bias when $C = 0$.

Consider the scalar-endogenous ($k = 1$) [linear IV model](linear-iv-model-and-2sls-estimator.md) with $m \ge 1$ instruments, positive-definite error covariance $\Sigma \succ 0$ ($\sigma_\varepsilon^2, \sigma_v^2 > 0$, endogeneity correlation $\rho = \sigma_{\varepsilon v} / (\sigma_\varepsilon \sigma_v)$ with $0 < |\rho| < 1$), and the **Staiger–Stock local-to-zero sequence**

$$
\Pi_n = \frac{C}{\sqrt{n}}, \qquad C \in \mathbb{R}^m \text{ fixed}.
$$

Define the dimensionless vector $\lambda = \sigma_v^{-1} Q_{ZZ}^{1/2} C \in \mathbb{R}^m$ and **concentration parameter** $\mu^2 = \|\lambda\|_2^2 = C^\top Q_{ZZ} C / \sigma_v^2$.

**Theorem (Staiger–Stock 1997, Theorem 1).** Under sampling satisfying $Z^\top Z / n \xrightarrow{p} Q_{ZZ} \succ 0$ and the joint Gaussian limit

$$
\Bigl(n^{-1/2} Z^\top \varepsilon,\; n^{-1/2} Z^\top V\Bigr) \xrightarrow{d} \Bigl(Q_{ZZ}^{1/2} \sigma_\varepsilon z_\varepsilon,\; Q_{ZZ}^{1/2} \sigma_v z_v\Bigr)
$$

where $(z_\varepsilon, z_v)$ are jointly standard normal in $\mathbb{R}^m$ with $\operatorname{Cov}(z_\varepsilon, z_v) = \rho I_m$:

$$
\hat{\beta}_{\mathrm{2SLS}} - \beta_0 \xrightarrow{d} \frac{\sigma_\varepsilon}{\sigma_v} \frac{(\lambda + z_v)^\top z_\varepsilon}{(\lambda + z_v)^\top (\lambda + z_v)}.
$$

In particular, $\hat{\beta}_{\mathrm{2SLS}}$ is **not consistent** for $\beta_0$; at $\lambda = 0$ (complete irrelevance), the limiting ratio $(\sigma_\varepsilon/\sigma_v) z_v^\top z_\varepsilon / \|z_v\|_2^2$ is distributed symmetrically about the OLS inconsistency $\sigma_{\varepsilon v} / \sigma_v^2$ (even though its mean fails to exist when $m = 1$).

## Depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)

## Proof depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md)
- [Continuous mapping theorem, integral form](../../../Probability/convergence-of-measures/continuous-mapping-theorem/continuous-mapping.md)
- [Slutsky's theorem (ratio form)](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)

## Expansion

Decomposing Staiger–Stock Theorem 1 into self-contained steps requires:

- **Continuous mapping of the 2SLS numerator and denominator:** writing $\hat{\beta}_{\mathrm{2SLS}} - \beta_0$ as $(X^\top P_Z \varepsilon) / (X^\top P_Z X)$, showing $n^{-1/2} Z^\top X$ converges in distribution to $\sigma_v Q_{ZZ}^{1/2}(\lambda + z_v)$, and verifying almost-sure positivity of $\|\lambda + z_v\|_2^2 > 0$ to apply continuous mapping.
- **Orthogonal decomposition at $\lambda = 0$:** writing $z_\varepsilon = \rho z_v + \sqrt{1 - \rho^2} \tilde{z}$ with $\tilde{z} \perp z_v$ to prove symmetry of the limiting ratio around $\sigma_{\varepsilon v} / \sigma_v^2$ (which equals $\rho \sigma_\varepsilon / \sigma_v$).

## Sources

- Douglas Staiger and James H. Stock, "Instrumental Variables Regression with Weak Instruments", *Econometrica* 65(3):557–586, 1997, [doi:10.2307/2171753](https://doi.org/10.2307/2171753), Section 3, Theorem 1 (pp. 560–564).

# Local-to-zero limit of two-stage least squares with weak instruments

Staiger and Stock are credited with the following limit and inconsistency claim. For $n$ observations, write the structural and first-stage equations as $Y=X\beta_0+\varepsilon$ and $X=Z\Pi_n+V$. Use the linear instrumental-variables model's estimator when its sample inverses exist and set it to zero otherwise. The sequence below allows $C=0$, so it does not impose the model's population relevance condition in that case.

Consider one endogenous regressor ($k = 1$), $m \ge 1$ instruments, positive-definite error covariance $\Sigma \succ 0$ (standard deviations $\sigma_\varepsilon, \sigma_v > 0$, endogeneity correlation $\rho = \sigma_{\varepsilon v} / (\sigma_\varepsilon \sigma_v)$ with $0 < |\rho| < 1$), and the **Staiger–Stock local-to-zero sequence**

$$
\Pi_n = \frac{C}{\sqrt{n}}, \qquad C \in \mathbb{R}^m \text{ fixed}.
$$

Define the dimensionless vector $\lambda = \sigma_v^{-1} Q_{ZZ}^{1/2} C \in \mathbb{R}^m$ and **concentration parameter** $\mu^2 = \|\lambda\|_2^2 = C^\top Q_{ZZ} C / \sigma_v^2$.

Under sampling satisfying $Z^\top Z / n \xrightarrow{p} Q_{ZZ} \succ 0$ and the joint Gaussian limit

$$
\Bigl(n^{-1/2} Z^\top \varepsilon,\; n^{-1/2} Z^\top V\Bigr) \xrightarrow{d} \Bigl(Q_{ZZ}^{1/2} \sigma_\varepsilon z_\varepsilon,\; Q_{ZZ}^{1/2} \sigma_v z_v\Bigr)
$$

where $(z_\varepsilon, z_v)$ are jointly Gaussian with standard normal marginals in $\mathbb{R}^m$ and $\operatorname{Cov}(z_\varepsilon, z_v) = \rho I_m$, the claimed non-Gaussian limit is

$$
\hat{\beta}_{\mathrm{2SLS}} - \beta_0 \xrightarrow{d} \frac{\sigma_\varepsilon}{\sigma_v} \frac{(\lambda + z_v)^\top z_\varepsilon}{(\lambda + z_v)^\top (\lambda + z_v)}.
$$

In particular, $\hat{\beta}_{\mathrm{2SLS}}$ is **not consistent** for $\beta_0$; at $\lambda = 0$ (complete irrelevance), the limiting ratio $(\sigma_\varepsilon/\sigma_v) z_v^\top z_\varepsilon / \|z_v\|_2^2$ is distributed symmetrically about the covariance ratio $\sigma_{\varepsilon v} / \sigma_v^2$ (even though its mean fails to exist when $m = 1$).

## Depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md): the equations and the estimator where its sample inverses exist, not a full-rank requirement at $C=0$.
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md): the assumptions on $Q_{ZZ}$ and $\Sigma$.
- [Multivariate normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md): the Gaussian score limit and its two standard marginals.
- [Convergence in distribution](../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Convergence in probability](../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md): apply the scalar criterion to the norm of the difference.

## Proof depends on

- [Two-stage least squares as a score map](two-stage-least-squares-as-a-score-map.md)
- [Non-Dirac Gaussian measures vanish on singletons](../../../Probability/high-dimensional-probability/non-dirac-gaussian-measures-vanish-on-singletons.md): the exceptional event $z_v=-\lambda$ for the standard Gaussian vector.
- [Polynomial lower tail bound for the absolute weak-instrument ratio](tails-of-the-weak-instrument-ratio.md)

## Expansion

Check the local sequence and scaling against Staiger and Stock, §3, Theorem 1. In the score map substitute $QC+W=\sigma_v Q^{1/2}(\lambda+z_v)$ with $Q=Q_{ZZ}$. To rule out consistency, test the error against $x\mapsto\min(1,|x|)$ and use the tail bound.

## Sources

- [Douglas Staiger and James H. Stock, *Instrumental Variables Regression with Weak Instruments*, Econometrica 65(3), 557–586 (1997)][staigerstock1997weak], §3, Theorem 1, pp. 560–564 (not read; unverified).
- Mathlib, [`MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean#L308-L315), for adjoining a component converging in probability to a constant.
- Mathlib, [`ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/HasGaussianLaw/Independence.lean#L339-L343), for independence of Gaussian blocks, not the instrumental-variables limit.

[staigerstock1997weak]: https://stock.scholars.harvard.edu/publications/instrumental-variables-regression-weak-instruments

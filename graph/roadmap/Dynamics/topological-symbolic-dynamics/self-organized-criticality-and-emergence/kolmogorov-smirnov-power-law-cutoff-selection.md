# Kolmogorov–Smirnov lower-cutoff selection for power laws

When the lower cutoff $x_{\min}$ of a power-law tail is unknown, Clauset, Shalizi and Newman estimate it by minimizing the Kolmogorov–Smirnov distance between the tail data and the fitted power law.

## Definition

Given a full dataset $z_1, \dots, z_N$ and any candidate cutoff $x_{\min}$ with tail subsample $T(x_{\min}) = \{z_i : z_i \ge x_{\min}\}$ of size $n(x_{\min}) \ge 1$ containing at least two distinct values, let $S_{x_{\min}}(x)$ be the empirical CDF on $T(x_{\min})$ and $P_{\hat{\alpha}(x_{\min}), x_{\min}}(x)$ the fitted power-law CDF (continuous or discrete) using the MLE $\hat{\alpha}(x_{\min})$. The **Clauset–Shalizi–Newman KS distance** is

$$
D(x_{\min}) = \sup_{x \ge x_{\min}} \bigl|S_{x_{\min}}(x) - P_{\hat{\alpha}(x_{\min}), x_{\min}}(x)\bigr|,
$$

and an estimated scaling cutoff $\hat{x}_{\min}$ is a minimizer of $D(x_{\min})$ over admissible candidate cutoffs in the sample.

## Depends on

- [Continuous Pareto power-law maximum likelihood estimator](pareto-power-law-maximum-likelihood-estimator.md)
- [Discrete power-law MLE](discrete-power-law-mle-and-ks-cutoff-selection.md)

## Proof depends on

None.

## Sources

- A. Clauset, C. R. Shalizi, and M. E. J. Newman, ["Power-law distributions in empirical data"](https://doi.org/10.1137/070710111), *SIAM Review* 51 (2009), no. 4, 661–703, Section 3.3, Equation (3.9).

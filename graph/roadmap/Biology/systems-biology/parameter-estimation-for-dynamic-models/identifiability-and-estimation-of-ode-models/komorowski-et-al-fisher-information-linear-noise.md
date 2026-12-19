# Komorowski-Costa-Rand-Stumpf theorem: closed-form Fisher information for stochastic chemical kinetics under the linear noise approximation

Under the linear noise approximation, time-series data from a stochastic reaction network are Gaussian with explicitly computable mean and covariance, so the Fisher information for the rate parameters has a closed form.

Let a reaction network in volume $\Omega$ have macroscopic state $\varphi(t;\theta)$ solving the rate equations and linear-noise fluctuations whose covariance $\Sigma(t;\theta)$ solves the linear Lyapunov-type ODE of the approximation. Let data be measured at times $t_1<\dots<t_m$, possibly with independent Gaussian measurement error, so that under the approximation the stacked data vector is Gaussian with mean $\mu(\theta)$ and covariance $S(\theta)$ built from $\varphi$, $\Sigma$ and the propagators between sampling times. Assume $\mu$ and $S$ are differentiable in $\theta$ and $S(\theta)$ is positive definite.

**Theorem (Komorowski, Costa, Rand and Stumpf, 2011).** Under the hypotheses above, the Fisher information matrix of the data is:

$$
I(\theta)_{ij}=\frac{\partial\mu}{\partial\theta_i}^{\top}S^{-1}\frac{\partial\mu}{\partial\theta_j}+\frac12\operatorname{tr}\Bigl(S^{-1}\frac{\partial S}{\partial\theta_i}S^{-1}\frac{\partial S}{\partial\theta_j}\Bigr).
$$

The second term is the information carried by fluctuations, absent from deterministic models, so intrinsic noise can make parameters identifiable that are not identifiable from mean behaviour; the Cramer-Rao inequality turns $I(\theta)^{-1}$ into a lower bound on estimator covariances.

## Depends on

- [Linear noise approximation of density-dependent reaction networks](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/linear-noise-approximation-of-density-dependent-reaction-networks.md)

## Proof depends on

- [Linear noise approximation of density-dependent reaction networks](../../../../Biology/systems-biology/stochastic-biochemical-dynamics/linear-noise-approximation/linear-noise-approximation-of-density-dependent-reaction-networks.md)
- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear noise approximation and the resulting Gaussian process for time-series data.
2. Mean and covariance ODEs and their parameter derivatives (sensitivity equations).
3. Fisher information formula for Gaussian observations.
4. Consequences for identifiability, robustness and experiment design.

## Sources

- [M. Komorowski, M. J. Costa, D. A. Rand and M. P. H. Stumpf, *Sensitivity, robustness, and identifiability in stochastic chemical kinetics models*, Proceedings of the National Academy of Sciences USA 108(21) (2011), 8645-8650.](https://doi.org/10.1073/pnas.1015814108)

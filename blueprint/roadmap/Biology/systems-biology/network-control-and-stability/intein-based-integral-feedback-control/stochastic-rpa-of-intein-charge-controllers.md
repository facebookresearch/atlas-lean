# Stochastic RPA of intein-charge controllers

This page concerns intein-based integral controllers in the stochastic setting, where the closed loop is a continuous-time Markov chain on molecular copy numbers. It asks what the stationary mean of the regulated output is when this chain is ergodic.

**Setting.** A regulated network with species $X_1,\dots,X_L$ is in feedback with a controller network with species $Z_1,\dots,Z_M$. The controller acts only on the input species $X_1$ and senses only the regulated output $X_L$. The closed loop is modeled as a continuous-time Markov chain on the copy numbers of all species, and each reaction fires at random with its propensity. Here $X_L$ also denotes the random copy number of the regulated output, and $x_L$ denotes its value in a propensity. Each controller species $Z_i$ contains $q_i^+$ active C-terminal and $q_i^-$ active N-terminal split-intein segments; set $q = (q_1^+ - q_1^-,\dots,q_M^+ - q_M^-)^\top$. The setpoint and sensing reactions are

$$\varnothing \xrightarrow{\ \mu_i + \theta_i x_L\ } Z_i\qquad (i = 1,\dots,M),$$

with $\mu = (\mu_i) \ge 0$, $\theta = (\theta_i) \ge 0$, such that $q^\top\mu$ and $q^\top\theta$ are nonzero and of opposite signs (for example $q^\top\mu > 0 > q^\top\theta$, as in the antithetic case). Let $z = (z_1,\dots,z_M)^\top$ be the copy numbers of the controller species. All other controller reactions (splicing of complementary intein halves, binding, conversion, actuation of $X_1$) conserve the net charge $q^\top z$. There is no dilution of controller species. The chain is ergodic (a stochastic notion of stability) when it has a unique stationary distribution $\pi$ to which its distribution converges from every initial state. $\mathbb{E}_\pi$ denotes the expectation under $\pi$.

**Theorem.** In the stochastic setting, if the closed-loop Markov chain is ergodic, the stationary mean satisfies $\mathbb{E}_\pi[X_L] = -q^\top\mu/q^\top\theta$.

## Expansion

Every reaction other than setpoint and sensing leaves $q^\top z$ unchanged. So the identity $\frac{d}{dt}q^\top z = q^\top\mu + (q^\top\theta)\,x_L$ of the deterministic case holds for expectations of the reaction propensities, and ergodicity gives the stationary mean.

## Depends on

- [Perfect adaptation](../../integral-feedback-and-perfect-adaptation/has-perfect-adaptation.md)

## Proof depends on

None.

## Sources

- Anastassov S, Filo M, Chang CH, Khammash M, "A cybergenetic framework for engineering intein-mediated integral feedback control systems", Nat Commun (2023), Remark 1.2 (the remark after Theorem 1) and Supplementary Information Section 2, <https://doi.org/10.1038/s41467-023-36863-9>, PMCID PMC10008564.

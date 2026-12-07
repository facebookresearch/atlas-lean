# Critical fecundity in the stochastic LPA model

This page concerns the larva–pupa–adult (LPA) model of flour-beetle dynamics with bounded random fluctuations in stage survival, fecundity and habitat volume. It asks how adult fecundity decides between extinction and persistence of the beetle population.

The stochastic LPA model is

$$\ell_{t+1} = ba_t\exp\Bigl(-\frac{\kappa_{el}\ell_t + \kappa_{ea}a_t}{V_{t+1}} + \xi^l_t\Bigr),\qquad p_{t+1} = (1-\mu_l)\ell_t\exp(\xi^p_t),\qquad a_{t+1} = \Bigl(p_t\exp\Bigl(-\frac{\kappa_{pa}a_t}{V_{t+1}}\Bigr) + (1-\mu_a)a_t\Bigr)\exp(\xi^a_t),$$

where the symbols mean the following:

- $\ell_t$, $p_t$ and $a_t$ are the densities of larvae, pupae and adults at time $t$.
- $b > 0$ is the fecundity, that is, the birth rate of larvae per adult.
- $\kappa_{el},\kappa_{ea},\kappa_{pa} > 0$ are the cannibalism coefficients of eggs by larvae, eggs by adults and pupae by adults.
- $\mu_l,\mu_a \in (0,1)$ are the larval and adult mortality rates.
- $V_t$ is the volume of the habitat.
- $\xi^l_t,\xi^p_t,\xi^a_t$ are the logarithms of the multiplicative environmental effects on each stage.

Assume that $\xi^l_t,\xi^p_t,\xi^a_t$ and $V_t$ are ergodic stationary sequences with $\xi^i_t,\log V_t \in (-M,M)$ for some $M > 0$, and $(1-\mu_a)e^{\xi^a_t} \le 1-\delta$ for some $\delta > 0$ almost surely. $\mathbb E$ denotes expectation.

The model is a single-species random matrix model with stage vector $X_t = (\ell_t,p_t,a_t) \in \mathbb{R}_+^3$. For $x = (\ell,p,a)$, write $\|x\| = \ell + p + a$. Let $K = b\,e^{2M-1}/\kappa_{ea}$ and $S = [0,K] \times [0,Ke^M] \times [0,Ke^{3M}/\delta]$. Let $S_0 = \{x \in S : \|x\| = 0\}$ and $S_\eta = \{x \in S : \|x\| \le \eta\}$. Given $X_0 = x$, the empirical occupation measure is $\Pi_t^x = \frac1t \sum_{s=1}^t \delta_{X_s}$, where $\delta_y$ is the Dirac measure at $y$. The model is **stochastically persistent** if for every $\varepsilon > 0$ there is $\eta > 0$ such that, almost surely, $\Pi_t^x(S_\eta) \le \varepsilon$ for all large $t$ and all $x \in S \setminus S_0$.

**Theorem.** Under these hypotheses, there is a critical fecundity $b_{\mathrm{crit}} > 0$ such that $(\ell_t,p_t,a_t) \to 0$ almost surely if $b < b_{\mathrm{crit}}$ and the model is stochastically persistent if $b > b_{\mathrm{crit}}$. If moreover $\xi^l_t = \xi^p_t = \xi^a_t$ almost surely with $\mathbb E\xi^l_t = 0$, then $b_{\mathrm{crit}} = \mu_a/(1-\mu_l)$.

These bounded-noise hypotheses exclude the normally distributed noise of the classical LPA experiments, for which the source states the conclusion only as a conjecture.

## Sources

- Gregory Roth, Sebastian J. Schreiber, "Persistence in fluctuating environments for interacting structured populations", arXiv (2013); Journal of Mathematical Biology (2014). Section 5 (Theorem 5.2). <https://doi.org/10.48550/arXiv.1304.1862>. Published version: Journal of Mathematical Biology 69(5) (2014), 1267–1317, <https://doi.org/10.1007/s00285-013-0739-6>; the locator above refers to the arXiv version.

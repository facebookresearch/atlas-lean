# Global stability of infection-free waning

This page concerns the staged waning-immunity model when nobody is infected and nobody is boosted. It asks where the susceptible population settles in that case, and how fast it gets there.

**Model.** Split the susceptible class of an SIRS-type model into immunity stages $S_0, S_1, \dots, S_n$, from maximal immunity ($S_0$, entered at recovery or vaccination) to none ($S_n$, entered at birth), with transmission rates $0 \le \beta_0 \le \beta_1 \le \dots \le \beta_n$ and $\beta_0 < \beta_n$. $S_i$ is the fraction of the population in stage $i$ and $I$ the fraction of infectives. Immunity wanes stage by stage at rate $\delta$; infectives recover at rate $r$ straight into $S_0$; births and deaths occur at equal rate $\mu$; and a fraction $p_i \in [0,1]$ of stage $i$ is boosted at rate $\omega$ back into $S_0$ ($p_0 = 0$). With $\omega_i = p_i\omega$, $\delta_i = (1-p_i)\delta$ and the normalization $\sum_i S_i + I = 1$,

$$
\begin{aligned}
\dot S_0 &= \sum_{i=1}^n \omega_i S_i - \delta S_0 + rI - \beta_0 I S_0 - \mu S_0,\\
\dot S_i &= -\omega_i S_i + \delta_{i-1}S_{i-1} - \delta_i S_i - \beta_i I S_i - \mu S_i, \qquad 0 < i < n,\\
\dot S_n &= \mu - \omega_n S_n + \delta_{n-1}S_{n-1} - \beta_n I S_n - \mu S_n,\\
\dot I &= I\sum_{i=0}^n \beta_i S_i - (r+\mu) I .
\end{aligned}
$$

Here $\sum_{i=1}^n$ and $\sum_{i=0}^n$ denote sums over $i = 1, \dots, n$ and over $i = 0, \dots, n$, and $\sum_i$ is short for $\sum_{i=0}^n$. $\dot S_i$ and $\dot I$ are time derivatives. The feasible region is the set of states with every $S_i \ge 0$, $I \ge 0$ and $\sum_i S_i + I = 1$.

No vaccination means $p_i = 0$ for every $i$, so $\omega_i = 0$ and $\delta_i = \delta$. An equilibrium is globally exponentially stable when every solution that starts in the feasible region with $I(0) = 0$ converges to it exponentially fast.

**Theorem.** With $I(0) = 0$ and no vaccination, the unique equilibrium is $S_n = 1$, $S_i = 0$ for $i < n$, and it is globally exponentially stable.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Without infection the susceptible subsystem is linear with lower bidiagonal Jacobian having eigenvalues $-\delta - \mu$ (repeated) and $-\mu$; the left eigenvector $(1,\dots,1)$ for $-\mu$ encodes conservation, and variation of parameters gives exponential convergence to $e_n$, the state with $S_n = 1$ and all other $S_i = 0$.

## Sources

- Shoshana Elgart, "A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity", *Journal of Mathematical Biology* 87 (2023), 61, <https://doi.org/10.1007/s00285-023-01994-6>. Preprint version: arXiv:2109.05605 (2021), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.2109.05605>.

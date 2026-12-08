# Unique minimizer of the CIR Chernoff exponent

This page concerns the optimization of the exponent in the Chernoff bound on the threshold hitting time of an SI epidemic driven by a Cox–Ingersoll–Ross rate. It asks when this exponent has a minimizer inside the admissible interval and how the minimizer depends on the threshold.

**Setting.** In a closed population let $S_t \in [0,1]$ be the susceptible fraction of an SI epidemic, $dS_t/dt = -\beta_t S_t(1 - S_t)$, $S_0 = s_0 \in (0,1)$, with random transmission rate $\beta_t = \varphi(t)P_t$, where $\varphi > 0$ is a deterministic intervention profile and $(P_t)_{t\ge0}$ a positive stochastic process describing the uncontrolled infection rate. Let $H_t = \int_0^t \beta_s\,ds$ be the **integrated transmission intensity**. Take $\varphi \equiv 1$ (no intervention), so that $H_t = \int_0^t P_s\,ds$, and let $P$ be the Cox–Ingersoll–Ross process $dP_t = \kappa(\eta - P_t)dt + \sigma\sqrt{P_t}\,dW_t$, where $\kappa$, $\eta$ and $\sigma$ are positive constants, $W$ is a standard Wiener process and $P_0 = p_0 > 0$. Write $\mathbb E_{p_0}[\cdot] = \mathbb E[\cdot \mid P_0 = p_0]$. Fix a time $t > 0$ and a threshold $M$ for $H_t$.

Let $\lambda_c = \kappa^2/(2\sigma^2)$ and, for $0 < \lambda < \lambda_c$ with $\gamma = \sqrt{\kappa^2 - 2\sigma^2\lambda}$,

$$B(t,\lambda) = \frac{2\lambda\,(e^{\gamma t} - 1)}{(\gamma+\kappa)(e^{\gamma t} - 1) + 2\gamma}, \qquad A(t,\lambda) = \frac{2\kappa\eta}{\sigma^2}\ln\frac{2\gamma\,e^{(\gamma+\kappa)t/2}}{(\gamma+\kappa)(e^{\gamma t} - 1) + 2\gamma}.$$

Write $\Lambda_t(\lambda) = A(t,\lambda) + B(t,\lambda)p_0$, so that $\Lambda_t(\lambda) = \ln \mathbb E_{p_0}[e^{\lambda H_t}]$, and $\Lambda_t'(\lambda_c-) = \lim_{\lambda\uparrow\lambda_c}\partial_\lambda\Lambda_t(\lambda)$, which is finite for fixed $t$.

**Proposition.** The exponent $-\lambda M + \Lambda_t(\lambda)$ is strictly convex in $\lambda$, and if $\mathbb E_{p_0}[H_t] < M < \Lambda_t'(\lambda_c-)$ it has a unique minimizer $\lambda^*(M) \in (0,\lambda_c)$, the solution of $\partial_\lambda\Lambda_t(\lambda) = M$, which increases strictly in $M$ on that interval.

The source prints the existence of the interior minimizer under the hypothesis $M > \mathbb{E}_{p_0}[H_t^{CIR}]$ alone. The statement above keeps the page's additional upper bound $M < \Lambda_t'(\lambda_c-)$, under which the first-order condition has a root in $(0,\lambda_c)$.

## Proof sketch

Since $\partial_\lambda\Lambda_t(0) = \mathbb E_{p_0}[H_t]$ and $\partial_\lambda\Lambda_t$ is strictly increasing, the first-order condition $\partial_\lambda\Lambda_t(\lambda)=M$ has a root in $(0,\lambda_c)$ exactly for $M$ between these two derivatives.

## Sources

- León A. Valencia, Raúl Alejandro Morán-Vásquez and Duván H. Cataño Salazar, "Modeling transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and preliminary intervention strategies", *Mathematical Biosciences and Engineering* 23 (2026), 1995–2017, <https://doi.org/10.3934/mbe.2026073>. Preprint version: arXiv:2604.02224 (2026), Proposition 2.9, <https://doi.org/10.48550/arXiv.2604.02224>.

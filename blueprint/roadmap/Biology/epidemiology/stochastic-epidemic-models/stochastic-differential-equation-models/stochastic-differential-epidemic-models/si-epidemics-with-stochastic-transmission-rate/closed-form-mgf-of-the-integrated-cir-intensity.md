# Closed-form MGF of the integrated CIR intensity

This page concerns the integrated transmission intensity of an SI epidemic without intervention when the infection rate is a Cox–Ingersoll–Ross process. It asks for a closed form of the moment generating function of this intensity and for its range of validity.

**Setting.** In a closed population let $S_t \in [0,1]$ be the susceptible fraction of an SI epidemic, $dS_t/dt = -\beta_t S_t(1 - S_t)$, $S_0 = s_0 \in (0,1)$, with random transmission rate $\beta_t = \varphi(t)P_t$, where $\varphi > 0$ is a deterministic intervention profile and $(P_t)_{t\ge0}$ a positive stochastic process describing the uncontrolled infection rate. Let $H_t = \int_0^t \beta_s\,ds$ be the **integrated transmission intensity**. Take $\varphi \equiv 1$ (no intervention), so that $H_t = \int_0^t P_s\,ds$, and let $P$ be the Cox–Ingersoll–Ross process $dP_t = \kappa(\eta - P_t)dt + \sigma\sqrt{P_t}\,dW_t$, where $\kappa$, $\eta$ and $\sigma$ are positive constants, $W$ is a standard Wiener process and $P_0 = p_0 > 0$.

**Proposition.** For $0 < \lambda < \lambda_c = \kappa^2/(2\sigma^2)$
$$\mathbb E[e^{\lambda H_t}\mid P_0 = p_0] = \exp\{A(t,\lambda) + B(t,\lambda)p_0\},$$
where, with $\gamma = \sqrt{\kappa^2 - 2\sigma^2\lambda}$,
$$B(t,\lambda) = \frac{2\lambda\,(e^{\gamma t} - 1)}{(\gamma+\kappa)(e^{\gamma t} - 1) + 2\gamma}, \qquad A(t,\lambda) = \frac{2\kappa\eta}{\sigma^2}\ln\frac{2\gamma\,e^{(\gamma+\kappa)t/2}}{(\gamma+\kappa)(e^{\gamma t} - 1) + 2\gamma},$$
the solutions of the Riccati system $\partial_tB = \tfrac12\sigma^2B^2 - \kappa B + \lambda$, $\partial_tA = \kappa\eta B$, $A(0,\lambda) = B(0,\lambda) = 0$.

## Proof sketch

The CIR process is affine, so the Laplace transform of its time integral solves Riccati equations.

## Sources

- León A. Valencia, Raúl Alejandro Morán-Vásquez and Duván H. Cataño Salazar, "Modeling transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and preliminary intervention strategies", *Mathematical Biosciences and Engineering* 23 (2026), 1995–2017, <https://doi.org/10.3934/mbe.2026073>. Preprint version: arXiv:2604.02224 (2026), Proposition 2.7 (with $A$ and $B$ from Proposition 2.6), <https://doi.org/10.48550/arXiv.2604.02224>.

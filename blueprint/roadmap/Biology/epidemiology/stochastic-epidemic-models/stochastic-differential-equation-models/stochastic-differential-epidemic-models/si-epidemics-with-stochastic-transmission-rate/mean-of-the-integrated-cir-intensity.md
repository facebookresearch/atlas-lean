# Mean of the integrated CIR intensity

This page concerns the integrated transmission intensity of an SI epidemic without intervention when the infection rate follows a Cox–Ingersoll–Ross process. It gives the expected cumulative intensity up to a fixed time.

**Setting.** In a closed population let $S_t \in [0,1]$ be the susceptible fraction of an SI epidemic, $dS_t/dt = -\beta_t S_t(1 - S_t)$, $S_0 = s_0 \in (0,1)$, with random transmission rate $\beta_t = \varphi(t)P_t$, where $\varphi > 0$ is a deterministic intervention profile and $(P_t)_{t\ge0}$ a positive stochastic process describing the uncontrolled infection rate. Let $H_t = \int_0^t \beta_s\,ds$ be the **integrated transmission intensity**. In the CIR equation below, $\kappa$, $\eta$ and $\sigma$ are positive constants, $W$ is a standard Wiener process and $p_0 > 0$ is the initial value of $P$.

**Lemma.** With $\varphi \equiv 1$ (no intervention), so that $H_t = \int_0^t P_s\,ds$, and the Cox–Ingersoll–Ross process $dP_t = \kappa(\eta - P_t)dt + \sigma\sqrt{P_t}\,dW_t$ started at $P_0 = p_0$, $\mathbb E[H_t] = \int_0^t [\eta + (p_0 - \eta)e^{-\kappa s}]\,ds$.

## Sources

- León A. Valencia, Raúl Alejandro Morán-Vásquez and Duván H. Cataño Salazar, "Modeling transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and preliminary intervention strategies", *Mathematical Biosciences and Engineering* 23 (2026), 1995–2017, <https://doi.org/10.3934/mbe.2026073>. Preprint version: arXiv:2604.02224 (2026), Lemma 2.5, <https://doi.org/10.48550/arXiv.2604.02224>.

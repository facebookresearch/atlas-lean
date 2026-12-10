# Positive equilibrium under linear recruitment

This page concerns a stage-structured mosquito model with phase-type biting dwell times in which juvenile recruitment is linear, so it is proportional to the number of ovipositing adults. It asks when the model has a positive equilibrium. The answer is given in terms of the basic offspring number.

A **phase-type distribution** $\mathrm{PH}(\vec\alpha, A)$ is the absorption time of a continuous-time Markov chain with $n$ transient states, initial distribution $\vec\alpha$ over them and transient rate matrix $A$ ($a_{ij} \ge 0$ for $i \ne j$, $a_{jj} < 0$), with exit-rate vector $-A\vec 1$. Here $\vec 1$ is the vector of ones and $I$ is the identity matrix.

**Model.** Juveniles $J$, biting-stage adults $\vec B = (B_1, \dots, B_n)^T$, ovipositing adults $V$ and resting adults $R$ obey

$$\begin{aligned}
\dot J &= \varphi(V, J) - (\rho_J + \mu_J) J, &
\dot{\vec B} &= (\rho_J J + \gamma_R R)\,\vec\alpha + A^{T}\vec B - \mu \vec B,\\
\dot V &= -(A\vec 1)^{T}\vec B - (\gamma_V + \mu) V, &
\dot R &= \gamma_V V - (\gamma_R + \mu) R,
\end{aligned}$$

so the biting dwell time is $\mathrm{PH}(\vec\alpha, A)$ (linear chain trick). Here $\rho_J$ is maturation, $\mu_J, \mu$ are death rates, and $\gamma_V, \gamma_R$ are the rates of leaving oviposition and rest. The recruitment $\varphi(V,J)$ has $\phi_V = \partial_V\varphi(0,0)$ and $\phi_J = \partial_J\varphi(0,0)$. In linear recruitment $\varphi = \phi V$, the constant $\phi$ is the per-capita recruitment rate of ovipositing adults. A **positive equilibrium** is an equilibrium at which all the population sizes are positive.

Define

$$\tau = \vec\alpha^{T}(\mu I - A)^{-1}(-A\vec 1), \qquad n_G = \left(1 - \tau\,\frac{\gamma_V}{\mu + \gamma_V}\,\frac{\gamma_R}{\mu + \gamma_R}\right)^{-1},$$

where $\tau$ is the probability of leaving the biting state alive and $n_G$ is the expected number of gonotrophic cycles. The **basic offspring number** is

$$\mathcal N_0 = \tau \times \frac{\phi_V}{\mu + \gamma_V} \times \frac{\rho_J}{\rho_J + \mu_J - \phi_J} \times n_G.$$

**Theorem.** For linear recruitment $\varphi = \phi V$ a positive equilibrium exists only in the degenerate case $\mathcal N_0 = 1$.

## Sources

- K. J. Dahlin, M. A. Robert, L. M. Childs, "Once bitten, twice shy: a modeling framework for incorporating heterogeneous mosquito biting into transmission models", Bulletin of Mathematical Biology (2025), Corollary 2, <https://doi.org/10.1007/s11538-025-01540-z>, PMCID PMC12528224.

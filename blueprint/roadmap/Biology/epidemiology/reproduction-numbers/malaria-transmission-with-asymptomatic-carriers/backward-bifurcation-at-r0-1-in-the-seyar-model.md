# Backward bifurcation at R0 = 1 in the SEYAR model

This page asks whether $\mathcal R_0 < 1$ is enough to rule out endemic equilibria of the SEYAR malaria model. In other words, it asks whether the stability of the disease-free equilibrium below threshold is global, and which kind of bifurcation the model undergoes at $\mathcal R_0 = 1$.

**Model.** Let $\varepsilon = E/N_H$ be the exposed proportion of humans, and let

$$u(\varepsilon) = u_{\mathrm{high}} + (u_{\mathrm{low}} - u_{\mathrm{high}})\,e^{\varepsilon_0 - \varepsilon}, \qquad \varepsilon_0 = \varepsilon(0),$$

be the proportion protected by naturally acquired immunity. Here $0 \le u_{\mathrm{low}} < u_{\mathrm{high}} < 1$ are its lower and upper thresholds, and $0 \le \varepsilon_0 \le \ln\big(u_{\mathrm{high}}/(u_{\mathrm{high}} - u_{\mathrm{low}})\big)$. Humans $S, E, Y$ (symptomatic), $A$ (asymptomatic), $R$ with $N_H = S+E+Y+A+R$, and mosquitoes $M_S, M_E, M_I$ evolve by

$$\begin{aligned}
\dot S &= \Omega_H + \lambda_{RS}R - \Big(\sigma\beta_M\frac{M_I}{N_H} + \xi_H\Big)S, &
\dot E &= \sigma\beta_M\frac{M_I}{N_H}S - (\gamma + \xi_H)E,\\
\dot Y &= \gamma\big(1 - u(\varepsilon)\big)E - (\xi_H + \delta + \lambda_{YR})Y, &
\dot A &= \gamma\, u(\varepsilon)\,E - (\lambda_{AR} + \xi_H)A,\\
\dot R &= \lambda_{AR}A + \lambda_{YR}Y - (\lambda_{RS} + \xi_H)R, &
\dot M_S &= \Omega_M - \Big(\xi_M + \sigma\beta_Y\frac{Y}{N_H} + \sigma\beta_A\frac{A}{N_H}\Big)M_S,\\
\dot M_E &= \sigma\Big(\beta_Y\frac{Y}{N_H} + \beta_A\frac{A}{N_H}\Big)M_S - (\xi_M + \tau)M_E, &
\dot M_I &= \tau M_E - \xi_M M_I,
\end{aligned}$$

with biting rate $\sigma$, transmission probabilities $\beta_M$ (mosquito to human), $\beta_Y, \beta_A$ (symptomatic and asymptomatic human to mosquito), recruitment $\Omega_H, \Omega_M$, natural mortalities $\xi_H, \xi_M$, disease death $\delta$, progression rates $\gamma, \tau$, recovery rates $\lambda_{YR}, \lambda_{AR}$ and temporary immunity loss rate $\lambda_{RS}$. The disease-free equilibrium is $(\Omega_H/\xi_H, 0,0,0,0, \Omega_M/\xi_M, 0, 0)$. An endemic equilibrium is an equilibrium at which some of the infected classes $E, Y, A, M_E, M_I$ are positive.

**Threshold.** With $U_{\mathrm{low}} = e^{\varepsilon_0}(u_{\mathrm{low}} - u_{\mathrm{high}}) + u_{\mathrm{high}}$, the basic reproduction number is

$$\mathcal R_0 = \sqrt{\frac{\sigma^2\,\tau\,\gamma\,\Omega_M\,\xi_H\,\beta_M}{\xi_M^2(\gamma + \xi_H)(\tau + \xi_M)\,\Omega_H}\left(\frac{\beta_A U_{\mathrm{low}}}{\lambda_{AR} + \xi_H} + \frac{\beta_Y(1 - U_{\mathrm{low}})}{\lambda_{YR} + \xi_H + \delta}\right)},$$

and the disease-free equilibrium is locally asymptotically stable when $\mathcal R_0 < 1$ ([R0 and local stability of the SEYAR model](r0-and-local-stability-of-the-seyar-model.md)).

**Bifurcations.** A forward bifurcation at $\mathcal R_0 = 1$ means the following: as $\mathcal R_0$ crosses $1$ from below, a small positive, asymptotically stable endemic equilibrium appears and the disease-free equilibrium loses its stability. A backward bifurcation means the following: for $\mathcal R_0 < 1$, a small positive, unstable endemic equilibrium appears, while the disease-free equilibrium and a larger positive equilibrium are locally asymptotically stable. The auxiliary parameter $\Lambda$ is a combination of the model parameters. It comes from the centre-manifold analysis at $\mathcal R_0 = 1$ with $\beta_M$ as the bifurcation parameter. In that analysis, the second-order coefficient $a$ is a positive factor times a quantity whose sign depends only on the size of $\Lambda$.

**Theorem.** The stability for $\mathcal R_0 < 1$ is not global in general: a backward bifurcation can create endemic equilibria below threshold unless an auxiliary parameter $\Lambda$ satisfies $\Lambda < 1$.

## Depends on

- [R0 and local stability of the SEYAR model](r0-and-local-stability-of-the-seyar-model.md)

## Proof depends on

None.

## Sources

- J. B. Aguilar, J. B. Gutierrez, "An Epidemiological Model of Malaria Accounting for Asymptomatic Carriers", Bulletin of Mathematical Biology 82 (2020) 42, Section 5 (bifurcation analysis via the centre-manifold Theorem 7, $\Lambda$ in Eq. 10), <https://doi.org/10.1007/s11538-020-00717-y> (PMC7072066).

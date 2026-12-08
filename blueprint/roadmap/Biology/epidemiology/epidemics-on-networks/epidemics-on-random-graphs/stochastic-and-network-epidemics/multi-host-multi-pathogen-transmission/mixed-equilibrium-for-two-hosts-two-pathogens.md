# Mixed equilibrium for two hosts, two pathogens

This page concerns an SLIR model with two host species and two pathogens that spread within and between them, in the case where only pathogen 1 is above its threshold. It asks which equilibrium the system then has and how stable it is.

**Model.** Host species $p = 1, \dots, P$ have susceptible $S_p$, latent $L_{pv}$ and infectious $I_{pv}$ individuals for each pathogen $v = 1, \dots, V$, and recovered $R_p$. With birth rate $b_p$, per-capita death rate $d_p$, cross-species transmission rates $\beta_{pqv}$ (infectious hosts of species $q$ infecting susceptibles of species $p$ with pathogen $v$), latency exit rates $\varepsilon_{pv}$ and recovery rates $\gamma_{pv}$,

$$
\begin{aligned}
\dot S_p &= b_p - \Bigl(\sum_{q=1}^{P}\sum_{v=1}^{V}\beta_{pqv} I_{qv} + d_p\Bigr) S_p, &
\dot L_{pv} &= \sum_{q=1}^{P}\beta_{pqv} I_{qv} S_p - (\varepsilon_{pv} + d_p) L_{pv},\\
\dot I_{pv} &= \varepsilon_{pv} L_{pv} - (\gamma_{pv} + d_p) I_{pv}, &
\dot R_p &= \sum_{v=1}^{V}\gamma_{pv} I_{pv} - d_p R_p .
\end{aligned}
$$

Here $P = V = 2$. The disease-free equilibrium (DFE) has $S_p^0 = b_p/d_p$ for $p = 1, 2$ and all other compartments zero. For $v = 1, 2$, $\mathcal{R}_{0v}$ is the basic reproduction number of pathogen $v$ across both species, the spectral radius of the $2 \times 2$ matrix $\mathcal{B}_v$ with entries $\mathcal{B}_{pqv} = \beta_{pqv}\varepsilon_{qv}S_p^0/\bigl((\varepsilon_{qv}+d_q)(\gamma_{qv}+d_q)\bigr)$. A mixed equilibrium is an equilibrium at which some pathogens are present and others are absent: pathogen 1 is endemic when its compartments $L_{p1}, I_{p1}$ are at a positive level, and pathogen 2 is absent when $L_{p2} = I_{p2} = 0$ for $p = 1, 2$. The pathogen-2 subsystem is the set of equations for $L_{12}, L_{22}, I_{12}, I_{22}$.

**Theorem.** If pathogen 1 has $\mathcal{R}_{01} > 1$ and pathogen 2 has $\mathcal{R}_{02} \le 1$, the DFE is unstable and the system has a mixed equilibrium with pathogen 1 endemic and pathogen 2 absent, globally asymptotically stable with respect to the pathogen-2 subsystem.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Local stability threshold for the multi-host DFE](local-stability-threshold-for-the-multi-host-dfe.md)
- [Global stability of the multi-host DFE when R0 < 1](global-stability-of-the-multi-host-dfe-when-r0-1.md)

## Sources

- Clotilde Djuikem and Julien Arino, "Transmission of Multiple Pathogens Across Species", *Bulletin of Mathematical Biology* 87 (2025), 87, <https://doi.org/10.1007/s11538-025-01469-3>. Preprint version: arXiv:2405.20264 (2024), Theorem 4 (th:exist-mixed-EP), <https://doi.org/10.48550/arXiv.2405.20264>.

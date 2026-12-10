# Global stability of the multi-host DFE when R0 < 1

This page concerns an SLIR model in which several pathogens spread within and between several host species. It asks whether, below the threshold, the disease-free equilibrium (DFE) attracts every solution that starts in the feasible region, and not only the solutions that start near it.

**Model.** Host species $p = 1, \dots, P$ have susceptible $S_p$, latent $L_{pv}$ and infectious $I_{pv}$ individuals for each pathogen $v = 1, \dots, V$, and recovered $R_p$. With birth rate $b_p$, per-capita death rate $d_p$, cross-species transmission rates $\beta_{pqv}$ (infectious hosts of species $q$ infecting susceptibles of species $p$ with pathogen $v$), latency exit rates $\varepsilon_{pv}$ and recovery rates $\gamma_{pv}$,

$$
\begin{aligned}
\dot S_p &= b_p - \Bigl(\sum_{q=1}^{P}\sum_{v=1}^{V}\beta_{pqv} I_{qv} + d_p\Bigr) S_p, &
\dot L_{pv} &= \sum_{q=1}^{P}\beta_{pqv} I_{qv} S_p - (\varepsilon_{pv} + d_p) L_{pv},\\
\dot I_{pv} &= \varepsilon_{pv} L_{pv} - (\gamma_{pv} + d_p) I_{pv}, &
\dot R_p &= \sum_{v=1}^{V}\gamma_{pv} I_{pv} - d_p R_p .
\end{aligned}
$$

The disease-free equilibrium (DFE) has $S_p^0 = b_p/d_p$ and $L_{pv} = I_{pv} = R_p = 0$; $\mathcal{R}_0$ denotes the basic reproduction number of the system, the spectral radius of its next-generation matrix. Pathogens do not interact near the DFE, so the next-generation matrix is block diagonal by pathogen and $\mathcal{R}_0 = \max_v \mathcal{R}_{0v}$, where $\mathcal{R}_{0v}$ is the spectral radius of the block of pathogen $v$, the $P \times P$ matrix $\mathcal{B}_v$ with entries $\mathcal{B}_{pqv} = \beta_{pqv}\varepsilon_{qv}S_p^0/\bigl((\varepsilon_{qv}+d_q)(\gamma_{qv}+d_q)\bigr)$.

The feasible region is the set $\Omega$ of nonnegative states in which, for each $p$, the total population $N_p = S_p + \sum_{v=1}^{V}(L_{pv} + I_{pv}) + R_p$ satisfies $N_p \le b_p/d_p$.

**Theorem.** Consider the DFE of the model: if $\mathcal{R}_0 < 1$ it is globally asymptotically stable in the feasible region.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- Clotilde Djuikem and Julien Arino, "Transmission of Multiple Pathogens Across Species", *Bulletin of Mathematical Biology* 87 (2025), 87, <https://doi.org/10.1007/s11538-025-01469-3>. Preprint version: arXiv:2405.20264 (2024), Theorem th:GAS_R0 and its proof in the appendix "Proof of Theorem th:GAS_R0", <https://doi.org/10.48550/arXiv.2405.20264>.

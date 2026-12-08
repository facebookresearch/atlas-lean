# Local stability threshold for the multi-host DFE

This page concerns an SLIR model in which several pathogens spread within and between several host species. It asks how the local stability of the disease-free equilibrium (DFE) depends on the basic reproduction number of the system.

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

**Lemma.** The DFE is locally asymptotically stable if $\mathcal{R}_0 < 1$ and unstable if $\mathcal{R}_0 > 1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Clotilde Djuikem and Julien Arino, "Transmission of Multiple Pathogens Across Species", *Bulletin of Mathematical Biology* 87 (2025), 87, <https://doi.org/10.1007/s11538-025-01469-3>. Preprint version: arXiv:2405.20264 (2024), Lemma 1, <https://doi.org/10.48550/arXiv.2405.20264>.

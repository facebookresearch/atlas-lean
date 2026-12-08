# Outbreak probability for multiple pathogens

This page concerns the stochastic version of an SLIR model in which several pathogens spread within and between several host species. It asks how likely it is that a few initial infections near the disease-free equilibrium (DFE) cause an outbreak instead of dying out.

**Model.** Host species $p = 1, \dots, P$ have susceptible $S_p$, latent $L_{pv}$ and infectious $I_{pv}$ individuals for each pathogen $v = 1, \dots, V$, and recovered $R_p$. With birth rate $b_p$, per-capita death rate $d_p$, cross-species transmission rates $\beta_{pqv}$ (infectious hosts of species $q$ infecting susceptibles of species $p$ with pathogen $v$), latency exit rates $\varepsilon_{pv}$ and recovery rates $\gamma_{pv}$,

$$
\begin{aligned}
\dot S_p &= b_p - \Bigl(\sum_{q=1}^{P}\sum_{v=1}^{V}\beta_{pqv} I_{qv} + d_p\Bigr) S_p, &
\dot L_{pv} &= \sum_{q=1}^{P}\beta_{pqv} I_{qv} S_p - (\varepsilon_{pv} + d_p) L_{pv},\\
\dot I_{pv} &= \varepsilon_{pv} L_{pv} - (\gamma_{pv} + d_p) I_{pv}, &
\dot R_p &= \sum_{v=1}^{V}\gamma_{pv} I_{pv} - d_p R_p .
\end{aligned}
$$

The rates $b_p, d_p, \varepsilon_{pv}, \gamma_{pv}$ are positive and $\beta_{pqv} \ge 0$. The stochastic model is the continuous-time Markov chain whose events and rates are those of the model above. The disease-free equilibrium (DFE) has $S_p^0 = b_p/d_p$ and $L_{pv} = I_{pv} = R_p = 0$; $\mathcal{R}_0$ denotes the basic reproduction number of the system, the spectral radius of its next-generation matrix. Pathogens do not interact near the DFE, so the next-generation matrix is block diagonal by pathogen and $\mathcal{R}_0 = \max_v \mathcal{R}_{0v}$, where $\mathcal{R}_{0v}$ is the spectral radius of the block of pathogen $v$, the $P \times P$ matrix $\mathcal{B}_v$ with entries $\mathcal{B}_{pqv} = \beta_{pqv}\varepsilon_{qv}S_p^0/\bigl((\varepsilon_{qv}+d_q)(\gamma_{qv}+d_q)\bigr)$. A pathogen $v$ is supercritical when $\mathcal{R}_{0v} > 1$.

*(Branching approximation.)* Near the DFE, latent and infectious individuals of each (species, pathogen) pair form a multitype branching process with offspring generating functions, for $\mathbf{u} = (u^{\ell}_{pv}, u^{i}_{pv})_{p,v} \in [0,1]^{2PV}$,

$$
f^{\ell}_{pv}(\mathbf{u}) = \frac{\varepsilon_{pv} u^{i}_{pv} + d_p}{\varepsilon_{pv} + d_p}, \qquad
f^{i}_{pv}(\mathbf{u}) = \frac{\bigl(\sum_{q}\beta_{qpv} S^0_q u^{\ell}_{qv}\bigr) u^{i}_{pv} + \gamma_{pv} + d_p}{\Lambda_{pv}},
$$

with $\Lambda_{pv} = \sum_{q}\beta_{qpv} S^0_q + \gamma_{pv} + d_p$ the total event rate of an infectious individual of species $p$ with pathogen $v$ (the infections it causes, its recovery and its death), so that $f^{i}_{pv}(\mathbf 1) = 1$. A fixed point of the generating functions is a vector $\mathbf{z} = (z^{\ell}_{pv}, z^{i}_{pv})_{p,v} \in [0,1]^{2PV}$ with $f^{\ell}_{pv}(\mathbf{z}) = z^{\ell}_{pv}$ and $f^{i}_{pv}(\mathbf{z}) = z^{i}_{pv}$ for all $p, v$; the minimal fixed point is the one that is coordinatewise smallest, and $\mathbf{z}_{\cdot v}$ denotes its coordinates $(z^{\ell}_{qv}, z^{i}_{qv})_{q=1,\dots,P}$ for pathogen $v$. The initial condition has $\ell_{pv0}$ latent and $i_{pv0}$ infectious individuals of species $p$ with pathogen $v$. $\mathbb{P}_{\mathrm{ext}}$ is the probability that the branching process dies out, and $\mathbb{P}_{\mathrm{outbreak}}$ the probability that it does not. The matrix $(\beta_{pqv})_{p,q}$ is irreducible when its directed graph, with an edge from $q$ to $p$ when $\beta_{pqv} > 0$, is strongly connected.

**Theorem.** Starting from $\ell_{pv0}$ latent and $i_{pv0}$ infectious individuals,
$$
\mathbb{P}_{\mathrm{ext}} = \prod_{p=1}^{P}\prod_{v=1}^{V}\Bigl(\frac{\varepsilon_{pv} z^{i}_{pv} + d_p}{\varepsilon_{pv} + d_p}\Bigr)^{\ell_{pv0}} (z^{i}_{pv})^{i_{pv0}}, \qquad \mathbb{P}_{\mathrm{outbreak}} = 1 - \mathbb{P}_{\mathrm{ext}},
$$
where $\mathbf{z}$ is the minimal fixed point of the generating functions in $[0,1]^{2PV}$. The generating functions of pathogen $v$ involve only the coordinates $\mathbf z_{\cdot v}$, so $\mathbf z$ splits by pathogen: $\mathbf{z}_{\cdot v} = \mathbf{1}$ if $\mathcal{R}_{0v} \le 1$, and if $\mathcal{R}_{0v} > 1$ and the transmission matrix $(\beta_{pqv})_{p,q}$ is irreducible, every coordinate of $\mathbf{z}_{\cdot v}$ lies in $(0,1)$. In particular $\mathbf z=\mathbf 1$ if $\mathcal R_0\le1$, and $\mathbb P_{\mathrm{outbreak}}>0$ for a nonzero initial infection with a supercritical pathogen whose transmission matrix $(\beta_{pqv})_{p,q}$ is irreducible.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof sketch

While susceptibles are near $S^0_p$, infected individuals act independently, so the epidemic is a multitype branching process whose types are (latent or infectious) × species × pathogen. A latent individual either progresses (probability $\varepsilon_{pv}/(\varepsilon_{pv} + d_p)$) or dies; an infectious one either infects a susceptible of some species (and remains infectious) or is removed. The extinction probability from one ancestor of each type is the minimal fixed point of the offspring generating functions, and independence of initial ancestors gives the product. Each pathogen's types form a closed subprocess, and the threshold theorem for positive regular branching processes applies to each such block of the mean offspring matrix. Its part of the fixed point is below $\mathbf{1}$ exactly in the supercritical case, which coincides with $\mathcal{R}_{0v} > 1$ because the mean offspring matrix and the next-generation matrix share the same threshold; irreducibility of $(\beta_{pqv})_{p,q}$ makes the block of pathogen $v$ irreducible, so every type of a supercritical pathogen has extinction probability below 1. A subcritical pathogen keeps $\mathbf z_{\cdot v}=\mathbf 1$ even when $\mathcal R_0>1$. So a fixed point with every coordinate strictly between 0 and 1 exists only when every pathogen is supercritical with an irreducible transmission matrix.

## Related topics

- [Branching process approximation of early epidemics](../../../../stochastic-epidemic-models/branching-process-approximation-of-early-epidemi/README.md)

## Sources

- Clotilde Djuikem and Julien Arino, "Transmission of Multiple Pathogens Across Species", *Bulletin of Mathematical Biology* 87 (2025), 87, <https://doi.org/10.1007/s11538-025-01469-3>. Preprint version: arXiv:2405.20264 (2024), Theorem 2 (th:exists-q-multi-pv) and its existence proof in the appendix, which applies the threshold theorem to each diagonal block, <https://doi.org/10.48550/arXiv.2405.20264>.

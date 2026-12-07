# Symmetric threshold nets: sequential fixed points

This page is about threshold Boolean automata networks that have a symmetric interaction matrix with a non-negative diagonal and update one node at a time. It asks which kinds of attractors such a network can have.

**Threshold Boolean automata network.** A network of $n$ genes (or neurons) has states $x_i\in\{0,1\}$, an interaction matrix $W = (w_{ij})\in\mathbb{R}^{n\times n}$ ($w_{ij} > 0$: $j$ activates $i$; $w_{ij} < 0$: $j$ represses $i$; $w_{ij} = 0$: no arc) and thresholds $\theta\in\mathbb{R}^n$. The local transition function is

$$f_i(x) = H\Big(\sum_{j=1}^n w_{ij}x_j - \theta_i\Big),$$

with $H$ the Heaviside step function ($H(u) = 1$ if $u > 0$, else $0$). An *iteration mode* fixes the order of local updates. A *sequential* iteration mode updates one node at a time in a fixed cyclic order. The matrix $W$ is *symmetric* when $w_{ij} = w_{ji}$ for all $i, j$, and its diagonal coefficients are the self-weights $w_{ii}$.

**Attractors.** The configuration space $\{0,1\}^n$ is finite and the global map is deterministic, so every trajectory reaches either a fixed point or a limit cycle; these are the attractors, and the number of configurations in one is its period. A fixed point is an attractor of period $1$.

**Theorem.** If $W$ is symmetric with non-negative diagonal ($w_{ii}\ge 0$), then under any sequential iteration mode every attractor is a fixed point.

## Expansion

The theorem follows from a Lyapunov (energy) functional. For the sequential mode, $E(x) = -\tfrac12\sum_{i,j}w_{ij}x_ix_j + \sum_i\theta_ix_i$ does not increase when a single node is updated, and it strictly decreases whenever the node changes state (the tie case $u = 0$ always yields $0$, and $w_{ii}\ge 0$ controls the self-term), so no cycle of length greater than one can occur.

## Sources

- J. Demongeot, E. Goles, M. Morvan, M. Noual, S. Sené, *Attraction basins as gauges of robustness against boundary conditions in biological complex systems*, PLoS ONE 5 (2010), e11793, "Original Mendoza & Alvarez-Buylla Network", Theorem 2. <https://doi.org/10.1371/journal.pone.0011793> (PMCID: PMC2916819)

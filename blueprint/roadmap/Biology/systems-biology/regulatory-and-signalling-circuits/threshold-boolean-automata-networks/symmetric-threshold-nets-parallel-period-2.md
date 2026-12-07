# Symmetric threshold nets: parallel period ≤ 2

This page is about threshold Boolean automata networks that have a symmetric interaction matrix and update all their nodes at the same time. It asks which periods the attractors of such a network can have.

**Threshold Boolean automata network.** A network of $n$ genes (or neurons) has states $x_i\in\{0,1\}$, an interaction matrix $W = (w_{ij})\in\mathbb{R}^{n\times n}$ ($w_{ij} > 0$: $j$ activates $i$; $w_{ij} < 0$: $j$ represses $i$; $w_{ij} = 0$: no arc) and thresholds $\theta\in\mathbb{R}^n$. The local transition function is

$$f_i(x) = H\Big(\sum_{j=1}^n w_{ij}x_j - \theta_i\Big),$$

with $H$ the Heaviside step function ($H(u) = 1$ if $u > 0$, else $0$). An *iteration mode* fixes the order of local updates. Under *parallel* iteration all nodes are updated at once, so the global map sends $x$ to $(f_1(x),\dots,f_n(x))$. The matrix $W$ is *symmetric* when $w_{ij} = w_{ji}$ for all $i, j$.

**Attractors.** The configuration space $\{0,1\}^n$ is finite and the global map is deterministic, so every trajectory reaches either a fixed point or a limit cycle; these are the attractors, and the number of configurations in one is its period.

**Theorem.** If $W$ is symmetric, then under parallel iteration every attractor has period $1$ or $2$.

## Expansion

The theorem follows from a Lyapunov (energy) functional. Write $x(t)$ for the configuration at step $t$ of the parallel iteration. The two-step functional $E(x(t), x(t-1)) = -\sum_{i,j}w_{ij}x_i(t)x_j(t-1) + \sum_i\theta_i\big(x_i(t) + x_i(t-1)\big)$ is non-increasing and strictly decreases unless $x(t+1) = x(t-1)$, which forces period at most two.

## Sources

- J. Demongeot, E. Goles, M. Morvan, M. Noual, S. Sené, *Attraction basins as gauges of robustness against boundary conditions in biological complex systems*, PLoS ONE 5 (2010), e11793, "Original Mendoza & Alvarez-Buylla Network", Theorem 1. <https://doi.org/10.1371/journal.pone.0011793> (PMCID: PMC2916819)

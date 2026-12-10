# Force and diffusion are not jointly identifiable

Single-cell omics gives only cross-sectional snapshots of a stochastic process of cell states, with no trajectories. This page asks whether such snapshots can determine both the deterministic force and the noise of the process, and what this means for how the noise model must be chosen.

Let cell states $x \in \mathbb{R}^d$ (for example gene expression) follow the Itô SDE $dx = f(x)\,dt + \sqrt{2}\,G(x)\,dW$. Here $f:\mathbb{R}^d \to \mathbb{R}^d$ is the force field, $G:\mathbb{R}^d \to \mathbb{R}^{d\times d}$ is the intrinsic noise model, $W$ is a standard $d$-dimensional Wiener process, and $D = GG^{\mathsf T}$ is the diffusion tensor. Single-cell omics provides only **cross-sectional snapshots**: independent samples from the marginals $p_t$ (the density of $x(t)$) at a few times, with no trajectories.

**Proposition.** $f$ and $D$ cannot both be inferred from snapshots, so a prior on the noise model is required.

## Expansion

In practice the noise model is fixed from biophysics, such as the state-dependent diffusion of the chemical Langevin approximation of a reaction network.

## Sources

- S. Maddu, V. Chardès, M. J. Shelley, "Learning stochastic processes with intrinsic noise from cross-sectional biological data", Proceedings of the National Academy of Sciences of the USA (2025), Section 2.1 (Problem Statement). <https://doi.org/10.1073/pnas.2420621122> (PMC12452938)

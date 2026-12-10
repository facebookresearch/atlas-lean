# Force perturbations invisible to the marginals

Single-cell omics gives only cross-sectional snapshots of a stochastic process of cell states, with no trajectories. This page asks which changes to the force field of that process leave every snapshot distribution unchanged, so that the snapshots cannot tell the changed force from the original one.

Let cell states $x \in \mathbb{R}^d$ (for example gene expression) follow the Itô SDE $dx = f(x)\,dt + \sqrt{2}\,G(x)\,dW$. Here $f:\mathbb{R}^d \to \mathbb{R}^d$ is the force field, $G:\mathbb{R}^d \to \mathbb{R}^{d\times d}$ is the intrinsic noise model, $W$ is a standard $d$-dimensional Wiener process, and $D = GG^{\mathsf T}$ is the diffusion tensor. Single-cell omics provides only **cross-sectional snapshots**: independent samples from the marginals $p_t$ (the density of $x(t)$) at a few times, with no trajectories. The marginals obey the Fokker-Planck equation

$$\partial_t p_t = -\nabla \cdot \big[f\, p_t - \nabla \cdot (D\, p_t)\big],$$

where $\nabla\cdot$ is the divergence. Let $h:\mathbb{R}^d \to \mathbb{R}^d$ be a vector field added to the force. A density $p_t$ is radially symmetric about the origin when $p_t(x) = \pi_t(|x|)$ for a function $\pi_t$ of the radius $|x|$. A real $d \times d$ matrix $K$ is skew-symmetric when $K^{\mathsf T} = -K$.

**Theorem.** With $D$ and $p_0$ fixed, a force $f + h$ produces the same marginals as $f$ whenever

$$\nabla \cdot \big(h(x)\, p_t(x)\big) = 0 \quad \text{for all } t \ge 0 \text{ and all } x.$$

For example, if every $p_t$ is radially symmetric about the origin, then $h(x) = Kx$ with any skew-symmetric matrix $K$ satisfies this, so rotational (non-conservative) force components are invisible to the marginals.

## Expansion

Adding $h$ changes the right side of the Fokker-Planck equation by $-\nabla\cdot(h p_t)$, which vanishes under the stated condition, so the marginal path is unchanged. For radially symmetric $p_t(x) = \pi_t(|x|)$, $\nabla\cdot(Kx\,p_t) = p_t\, \mathrm{tr} K + (Kx)\cdot x\, \pi_t'(|x|)/|x| = 0$ because $\mathrm{tr}K = 0$ and $x^{\mathsf T}Kx = 0$. In practice the ill-posedness is removed by regularizing the force (for example an $\ell_2$ penalty on its Jacobian).

## Sources

- S. Maddu, V. Chardès, M. J. Shelley, "Learning stochastic processes with intrinsic noise from cross-sectional biological data", Proceedings of the National Academy of Sciences of the USA (2025), Section 2, Eq. 6 and the text after it. <https://doi.org/10.1073/pnas.2420621122> (PMC12452938)

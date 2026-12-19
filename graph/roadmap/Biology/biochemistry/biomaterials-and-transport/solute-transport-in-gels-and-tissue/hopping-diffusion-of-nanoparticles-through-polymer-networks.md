# Hopping diffusion of nanoparticles through polymer networks

In the scaling theory of Cai, Panyukov and Rubinstein, non-sticky nanoparticles moderately larger than the mesh of a polymer solid are trapped at short times but diffuse at long times by hopping between confinement cells; much larger particles stay trapped in solids.

Claims of the source (abstract level). Particles larger than the mesh size $a_x$ of unentangled networks, or the tube diameter $a_e$ of entangled polymer liquids, are trapped by network or entanglement cells. At long times they can diffuse by overcoming a free-energy barrier between neighbouring cells, and the terminal diffusion coefficient dominated by hopping is appreciable for particles moderately larger than $a_x$ or $a_e$. Much larger particles are permanently trapped by local network cells in polymer solids (networks and gels), whereas in polymer liquids (melts and solutions) they can still move once entanglement cells rearrange on the liquid's relaxation time. Hopping diffusion in entangled polymer liquids and networks has a weaker dependence on particle size than in unentangled networks, because entanglements can slide along chains.

## Context

Research frontier for nanoparticle transport in gels and tissue; the source mentions nano drug carriers in biological gels such as mucus. The regimes bear on nanoparticles or in-situ nanogels released into gels or tissue: whether they are smaller than, comparable to, or much larger than the local mesh changes their mobility.

## Remarks

The source's claims beyond the statement above.

Cai, Panyukov and Rubinstein (§§2–2.1) consider a non-sticky particle of diameter $d$ in a dry, permanently cross-linked network with equal strand lengths. The absolute temperature $T$ exceeds both the glass and crystallization transition temperatures. The number $N_x$ of Kuhn segments per strand is below the entanglement value $N_e$. Write $b$ for the Kuhn length, $a_x$ for the strand size and $q=d/a_x>1$. Many strands overlap: the authors model the network by $P$ independent networks occupying the same space, with $a_x\simeq b\sqrt{N_x}$ and $P\simeq\sqrt{N_x}\gg1$. Here $\simeq$ marks a scaling estimate, not equality or a limit with ratio one.

**Confinement and step.** For a displacement of length $s\ll d$ from the centre of a single cage, the authors estimate the change in its elastic energy by $\Delta U_{\mathrm{elem}}\simeq k_B T\,q(s/a_x)^2$, where $k_B$ is Boltzmann's constant. They represent this [quadratic confinement](elementary-network-cage-model.md) by a virtual chain with effective monomer count $n_{\mathrm{cage}}\simeq N_x/q$ (§2.1.1, Eqs. (1)–(2); Appendix C.2, Eq. (C.4)). The particle changes cages in just one of the $P$ networks. With identical virtual chains, the [vector step equation](single-cage-hop-displacement.md) is exact within the model. The estimate for the step length is $\Delta r\simeq a_x/P\simeq b$ (§2.1.1, Eq. (5)).

**Barrier and diffusion.** The authors estimate the [barrier](nanoparticle-hop-energy-barrier.md) from one loop stretching around the particle (§2.1.2, Eq. (6)). In §2.2 they take the strand's Rouse relaxation time $\tau_x$ as the interval between attempts. They treat the probability of a sufficiently large opening as proportional to a Gaussian tail and the hopping contribution to the mean-square displacement as proportional to the number of steps (Eqs. (7) and (10)). Equations (6), (7) and (14) give these estimates for the barrier, waiting time and long-time hopping diffusion coefficient:

$$
\Delta U_{\mathrm{hop}}^{\mathrm{net}}\simeq k_B T q^2,\qquad
\tau_w^{\mathrm{net}}\simeq \tau_x q\exp(q^2),\qquad
D_{\mathrm{hop}}^{\mathrm{net}}\simeq \frac{b^2}{\tau_x}\frac{1}{q}\exp(-q^2).
$$

## Depends on

The first two links give background on free diffusion and swollen networks. The dry-network model uses the last two definitions.

- [Stokes–Einstein diffusivity of a sphere](stokes-einstein-diffusivity-of-a-sphere.md)
- [Mesh size of a swollen network](mesh-size-of-a-swollen-network.md)
- [Confinement by overlapping polymer network cages](elementary-network-cage-model.md)
- [Elastic free-energy barrier for a nanoparticle hop](nanoparticle-hop-energy-barrier.md)

## Proof depends on

- [Particle displacement when one polymer cage changes](single-cage-hop-displacement.md)

## Expansion

The force balance gives a displacement, not a hopping rate. A quantitative diffusion theorem still needs a precise relation between loop fluctuations, waiting times and long-time motion. The estimates in §§2.1–2.2 do not specify exact prefactors or error bounds. Comparisons with measured diffusivities are empirical.

## Sources

- L.-H. Cai, S. Panyukov and M. Rubinstein, *Hopping Diffusion of Nanoparticles in Polymer Matrices*, Macromolecules 48 (2015), 847–862, [PMC4325603](https://pmc.ncbi.nlm.nih.gov/articles/PMC4325603/): Abstract and §1 (regimes), §§2–2.1 (dry network and overlap), §2.1.1, Eqs. (1)–(5) and Appendix C.2, Eq. (C.4) (confinement and step), §2.1.2, Eq. (6) (barrier), §2.2, Eqs. (7), (10) and (14) (waiting time and diffusion).

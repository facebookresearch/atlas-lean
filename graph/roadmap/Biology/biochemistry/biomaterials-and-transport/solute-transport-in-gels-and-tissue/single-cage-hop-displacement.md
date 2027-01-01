# Particle displacement when one polymer cage changes

When a particle changes cages in just one of $P$ equally stiff networks, its equilibrium position shifts by $1/P$ of the vector between the two cage centres.

Consider the [elementary network model](elementary-network-cage-model.md) for a non-sticky particle larger than the mesh of a dry, monodisperse, unentangled permanent network. Let $P$ be a positive integer and $\mathbf r_1,\ldots,\mathbf r_P\in\mathbb R^3$ the initial cage centres. Let $\mathbf r\in\mathbb R^3$ satisfy force balance for these centres. Fix $i\in\{1,\ldots,P\}$. In network $i$ the particle enters a neighbouring cage with centre $\mathbf r_i+\mathbf a_x$, where $\mathbf a_x\in\mathbb R^3$ is the vector between the two centres. All other centres and the common positive stiffness stay fixed.

Suppose $\mathbf r+\Delta\mathbf r$ satisfies force balance for the new centres, where $\Delta\mathbf r\in\mathbb R^3$. Put $\delta\mathbf r_j=\mathbf r-\mathbf r_j$ for $1\le j\le P$. Then the step obeys both equations below, with the sum over all indices except $i$ (zero for $P=1$):

$$
\sum_{j\ne i}(\delta\mathbf r_j+\Delta\mathbf r)
  +(\delta\mathbf r_i+\Delta\mathbf r-\mathbf a_x)=\mathbf 0,
\qquad P\Delta\mathbf r-\mathbf a_x=\mathbf 0.
$$

Here $\mathbf a_x$ is a vector between specific cage centres; the scalar $a_x$ in the scaling estimate of Eq. (5) is the network strand size.

## Depends on

- [Confinement by overlapping polymer network cages](elementary-network-cage-model.md)

## Proof depends on

None.

## Sources

- L.-H. Cai, S. Panyukov and M. Rubinstein, *Hopping Diffusion of Nanoparticles in Polymer Matrices*, Macromolecules 48 (2015), 847–862, [PMC4325603](https://pmc.ncbi.nlm.nih.gov/articles/PMC4325603/): Abstract and §§2–2.1 (regime), §2.1.1, Figure 2, Eqs. (3)–(4) and the vector identity immediately before Eq. (5).

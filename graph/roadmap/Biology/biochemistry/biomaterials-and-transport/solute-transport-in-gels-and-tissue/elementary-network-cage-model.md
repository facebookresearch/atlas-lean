# Confinement by overlapping polymer network cages

Each of the overlapping networks confines the particle to a cage. In the model, every cage contributes a quadratic potential with the same stiffness about its own centre.

Consider a non-sticky particle of diameter $d>a_x>0$, where $a_x$ is the strand size in a dry, monodisperse, permanently cross-linked, unentangled network above its glass and crystallization transition temperatures. The model represents the network by $P$ independent, overlapping networks, with $P$ a positive integer. Let $\mathbf r_1,\ldots,\mathbf r_P\in\mathbb R^3$ be their cage centres. For stiffness $k>0$ and a real energy offset $C$ independent of the particle position $\mathbf r\in\mathbb R^3$, the model assigns the confinement potential

$$
U(\mathbf r)=C+\sum_{j=1}^{P}\frac{k}{2}\lVert\mathbf r-\mathbf r_j\rVert^2,
$$

where the norm is Euclidean. The force-balance condition for equilibrium is

$$
k\sum_{j=1}^{P}(\mathbf r-\mathbf r_j)=\mathbf 0.
$$

In the virtual-chain description of this balance, the common coefficient is $k_B T/(b^2 n_{\mathrm{cage}})$, with Boltzmann constant $k_B>0$, absolute temperature $T>0$, Kuhn length $b>0$ and the same effective monomer count $n_{\mathrm{cage}}>0$ in every virtual chain.

## Depends on

None.

## Proof depends on

None.

## Sources

- L.-H. Cai, S. Panyukov and M. Rubinstein, *Hopping Diffusion of Nanoparticles in Polymer Matrices*, Macromolecules 48 (2015), 847–862, [PMC4325603](https://pmc.ncbi.nlm.nih.gov/articles/PMC4325603/): Abstract and §§2–2.1 (particle and network), §2.1.1, Figure 2 and Eq. (3) (equal virtual chains and equilibrium), Appendix A, Eq. (A.6) (potential).

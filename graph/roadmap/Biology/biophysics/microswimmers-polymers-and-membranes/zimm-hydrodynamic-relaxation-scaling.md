# Zimm hydrodynamic-interaction relaxation theorem

With preaveraged hydrodynamic interaction, the Zimm model gives polymer relaxation times scaling as $N^{3/2}p^{-3/2}$ and a diffusion coefficient scaling as $N^{-1/2}$, so a coil moves like a sphere of radius comparable to its size.

Let a polymer of $N$ Kuhn segments of length $b>0$ be modelled as a Gaussian bead-spring chain in a solvent of viscosity $\eta_s>0$ at temperature $T>0$, with beads interacting hydrodynamically through the Oseen tensor, which is replaced by its average over the equilibrium Gaussian distribution, and with no excluded-volume interaction.

**Theorem (Zimm, 1956).** Under the hypotheses above, in the non-draining limit and to leading order as $N\to\infty$ for fixed mode index $p\ge1$,

$$
\tau_p=\frac{\eta_s b^3N^{3/2}}{\sqrt{3\pi}\,k_BT}\,p^{-3/2},\qquad D_G=\frac{8}{3\sqrt{6\pi^3}}\,\frac{k_BT}{\eta_s b\sqrt N}.
$$

## Depends on

None.

## Proof depends on

- [Rouse bead-spring relaxation spectrum](rouse-model-relaxation-spectrum.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bead-spring chain with Oseen hydrodynamic interaction between beads
2. Preaveraging of the Oseen tensor over the equilibrium Gaussian distribution and approximate diagonalization in Rouse-like modes
3. Asymptotics of relaxation times and of the hydrodynamic diffusion coefficient for long chains

## Sources

- [B. H. Zimm, *Dynamics of polymer molecules in dilute solution: viscoelasticity, flow birefringence and dielectric loss*, J. Chem. Phys. 24 (1956), 269-278](https://doi.org/10.1063/1.1742462)

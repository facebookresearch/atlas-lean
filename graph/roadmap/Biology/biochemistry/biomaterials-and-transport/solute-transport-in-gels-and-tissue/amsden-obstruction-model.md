# Amsden obstruction model for solute diffusion

In the Amsden model as presented by Axpe et al., a solute diffuses with the liquid through openings in a hydrogel. The polymer mesh is a stationary obstacle. The model treats the solute as a hard sphere and neglects intermolecular forces between the solute and the polymer.

Let $r_s>0$ be the hydrodynamic radius of the solute, $r_f>0$ the cross-sectional radius of a polymer fibre and $\xi>0$ the network correlation length (mean mesh size). For a solute with diffusivity $D_0>0$ in pure solvent, the model uses the probability of finding an opening in the mesh to define the normalized diffusivity

$$\frac{D_{\mathrm{obstruction}}}{D_0}=\exp\left[-\pi\left(\frac{r_s+r_f}{\xi+2r_f}\right)^2\right].$$

## Depends on

- [Stokes–Einstein diffusivity of a sphere](stokes-einstein-diffusivity-of-a-sphere.md)
- [Mesh size of a swollen network](mesh-size-of-a-swollen-network.md)

## Proof depends on

None.

## Sources

- E. Axpe, D. Chan, G. S. Offeddu, Y. Chang, D. Merida, H. Lopez Hernandez and E. A. Appel, “A Multiscale Model for Solute Diffusion in Hydrogels”, *Macromolecules* 52 (2019), 6889–6897, <https://doi.org/10.1021/acs.macromol.9b00753> (published version, PMC6764024.1, CC BY): Model Formulation, p. 6890, Eq. (1) and the following definition of $\xi$, Fig. 1 and Eq. (4) with the surrounding text (obstruction and fibre radius); Discussion, p. 6895, last paragraph before the conclusion (sphere and interaction assumptions).

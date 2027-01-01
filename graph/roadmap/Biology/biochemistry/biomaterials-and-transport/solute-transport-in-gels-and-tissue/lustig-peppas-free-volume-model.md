# Lustig–Peppas free-volume model for solute diffusion

In the free-volume model, a solute moves through transient voids between molecules in a hydrogel. In the formulation given by Axpe et al., the solute is a hard sphere of hydrodynamic radius $r_s>0$ and intermolecular forces between the solute and the polymer are neglected.

Let $D_0>0$ be the solute diffusivity in pure solvent, $0\leq\phi_p<1$ the polymer volume fraction in the gel and $C$ a dimensionless sieving factor. Let $Y>0$ be the ratio of the critical volume needed for the solute to move to the free volume available per molecule in the aqueous phase of the gel. The Lustig–Peppas model defines the normalized diffusivity by

$$\frac{D_{\mathrm{free\ volume}}}{D_0}=C\exp\left(-Y\frac{\phi_p}{1-\phi_p}\right).$$

In the volume approximation of Axpe et al., the solute volume $V_s>0$ stands for the critical volume and the mean void volume in water $V_{\mathrm{FVW}}>0$ stands for the available volume. The input for $Y$ is then $V_s/V_{\mathrm{FVW}}$. In their comparison of models, Axpe et al. use $C=1-r_s/\xi$ for the free-volume model alone, where $\xi>0$ is the network correlation length (mean mesh size).

## Depends on

- [Stokes–Einstein diffusivity of a sphere](stokes-einstein-diffusivity-of-a-sphere.md)
- [Mesh size of a swollen network](mesh-size-of-a-swollen-network.md)

## Proof depends on

None.

## Sources

- E. Axpe, D. Chan, G. S. Offeddu, Y. Chang, D. Merida, H. Lopez Hernandez and E. A. Appel, “A Multiscale Model for Solute Diffusion in Hydrogels”, *Macromolecules* 52 (2019), 6889–6897, <https://doi.org/10.1021/acs.macromol.9b00753> (published version, PMC6764024.1, CC BY): Model Formulation, p. 6890, Eqs. (1)–(3) and the definitions of $\xi$, $C$ and $Y$; Validation of the Model, p. 6891, paragraph comparing Eqs. (3) and (4) (choice of $C$); Discussion, p. 6895, last paragraph before the conclusion (sphere and interaction assumptions).

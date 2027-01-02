# Axpe’s weighting hypothesis for solute diffusion in hydrogels

Axpe et al. distinguish two routes through a hydrogel: motion through transient voids between molecules and motion with the liquid through the polymer mesh. They neglect simultaneous passage by both routes and intermolecular forces between the solute and the polymer.

Model the solute as a hard sphere of hydrodynamic radius $r_s>0$ and the voids as empty spheres. Write $r_{\mathrm{FV}}>0$ for the mean void radius in the gel and $r_{\mathrm{FVW}}>0$ for the mean void radius in water. The weighting reflects the assumption that free-volume transport predominates when $r_s$ is comparable to $r_{\mathrm{FV}}$ and that the mesh limits transport when $r_s$ is much larger.

Motivated by a Gaussian distribution of gel void radii with mean $r_{\mathrm{FV}}$ and breadth $\sigma_{\mathrm{VF}}$, Axpe et al. postulate the following weights for the free-volume and mesh routes, respectively:

$$A=\operatorname{erf}\left(\frac{r_{\mathrm{FV}}}{r_s}\right),\qquad 1-A=\operatorname{erfc}\left(\frac{r_{\mathrm{FV}}}{r_s}\right).$$

Here $\operatorname{erf}$ is the Gaussian error function and $\operatorname{erfc}$ its complement. The breadth $\sigma_{\mathrm{VF}}$ does not enter either weight. For a Gaussian tail in terms of the threshold’s displacement from the mean and the variance, see [Gaussian upper half-line probability](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-real-real-ici-eq-erf.md).

Let $D_0>0$ be the solute diffusivity in pure solvent and $0\leq\phi_p<1$ the polymer volume fraction. Write $F(C,Y)$ for the Lustig–Peppas normalized diffusivity at $\phi_p$ with sieving factor $C$ and volume ratio $Y$, and $B$ for the Amsden normalized diffusivity at solute radius $r_s$, fibre radius $r_f>0$ and mean mesh size $\xi>0$. For solute volume $V_s>0$ and mean void volume in water $V_{\mathrm{FVW}}>0$, the model prescribes the gel diffusivity $D$ by

$$\frac{D}{D_0}=A\,F\left(1,\frac{V_s}{V_{\mathrm{FVW}}}\right)+(1-A)\,B.$$

In the radius form of the model, the volume ratio in $F$ is $(r_s/r_{\mathrm{FVW}})^3$, while the weights use the mean void radius $r_{\mathrm{FV}}$ in the gel.

## Depends on

- [Lustig–Peppas free-volume model for solute diffusion](lustig-peppas-free-volume-model.md)
- [Amsden obstruction model for solute diffusion](amsden-obstruction-model.md)
- [Gauss error function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/erf.md)
- [Complementary error function](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md)

## Proof depends on

None.

## Sources

- E. Axpe, D. Chan, G. S. Offeddu, Y. Chang, D. Merida, H. Lopez Hernandez and E. A. Appel, “A Multiscale Model for Solute Diffusion in Hydrogels”, *Macromolecules* 52 (2019), 6889–6897, <https://doi.org/10.1021/acs.macromol.9b00753> (published version, PMC6764024.1, CC BY): Model Formulation, pp. 6890–6891, Eqs. (1)–(4) (normalization, routes and component models), Eq. (5) (weighted sum), the paragraphs between Eqs. (5) and (6) (forces, Gaussian breadth and weights), Eq. (6) and the following paragraph (radii and spherical model).

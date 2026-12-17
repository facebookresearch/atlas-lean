# Gaussian uniaxial true-stress difference after isotropic swelling

Consider an affine Gaussian network with preparation-state strand number density $\nu_r>0$. It swells isotropically without changing its polymer volume or strand count, multiplying each preparation length by $\lambda_0\ge 1$. Let $k_B$ be Boltzmann’s constant and $T>0$ the absolute temperature. For principal length ratios $\lambda_1,\lambda_2,\lambda_3>0$ measured from preparation, take the Gaussian free energy per unit unloaded swollen volume to be

$$W_s=\frac{k_BT\nu_r}{2\lambda_0^3}\sum_{i=1}^3(\lambda_i^2-1).$$

Impose homogeneous uniaxial deformation at fixed solvent content and fixed total volume, with equal transverse stretches and axial length ratio $\alpha>0$ from the unloaded swollen state. Let index $1$ denote the axial direction and indices $2,3$ the transverse directions. The principal Cauchy stresses, measured as normal forces per unit current area, obey $\sigma_i=\lambda_i\,\partial W_s/\partial\lambda_i-p$, where the derivative is taken before imposing the volume constraint and $p$ is the common pressure enforcing that constraint. With $\nu_s=\nu_r/\lambda_0^3$ the strand number density per unit swollen volume, the axial-minus-transverse stress is

$$\sigma_1-\sigma_2=\frac{k_BT\nu_r}{\lambda_0}(\alpha^2-\alpha^{-1})=k_BT\nu_s\lambda_0^2(\alpha^2-\alpha^{-1}).$$

## Depends on

- [Gaussian network stretching free energy](gaussian-network-stretching-free-energy.md)
- [Preparation-state strand number density](preparation-state-strand-number-density.md)

## Proof depends on

- [Formation-relative stretches in uniaxial deformation of a swollen network](formation-reference-uniaxial-stretches.md)

## Sources

- S. Panyukov, "Theory of Flexible Polymer Networks: Elasticity and Heterogeneities", Polymers 12(4), 767 (2020), doi:10.3390/polym12040767, Section 2, Eqs. (1) and (4) (quadratic energy and affine coefficient); Appendix A, Eq. (A4) (preparation-volume prefactor); Section 3.2, Eqs. (55) and (58) (stretch derivative and Gaussian uniaxial stress dependence).

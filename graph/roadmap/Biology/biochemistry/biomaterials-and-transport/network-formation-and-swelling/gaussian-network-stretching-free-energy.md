# Gaussian network stretching free energy

In the affine Gaussian network model, stretching a dry-referenced polymer network with principal stretches $\lambda_1, \lambda_2, \lambda_3 > 0$ costs $W_s = \frac{1}{2} N k T(\sum_\alpha \lambda_\alpha^2 - 3 - 2\ln J)$ per unit dry volume ($J = \lambda_1\lambda_2\lambda_3$); in the preparation-state phantom network model with junction functionality $f > 2$, the elastic free energy is $G \sum_{\alpha=1}^3 (\lambda_\alpha^2 - 1)/2$ with modulus $G = k T \nu(1 - 2/f)$.

**Dry-referenced affine Gaussian model.** Fix effective chain density $N > 0$ (number of network polymer chains per unit dry polymer volume), absolute temperature $T > 0$, Boltzmann's constant $k > 0$, and principal stretches $\lambda_1, \lambda_2, \lambda_3 > 0$ of the deformation gradient $F$ from the dry unstressed reference state (with volume ratio $J = \det F = \lambda_1\lambda_2\lambda_3$). The **affine Gaussian stretching free energy per unit dry polymer volume** is

$$
W_s(\lambda_1, \lambda_2, \lambda_3) = \frac{1}{2} N k T\big(\lambda_1^2 + \lambda_2^2 + \lambda_3^2 - 3 - 2\ln(\lambda_1 \lambda_2 \lambda_3)\big).
$$

For an isotropic deformation $\lambda_1 = \lambda_2 = \lambda_3 = \lambda = J^{1/3} > 0$, this simplifies to

$$
W_s^{\mathrm{iso}}(J) = \frac{3}{2} N k T\left(J^{2/3} - 1 - \frac{2}{3}\ln J\right).
$$

**Preparation-state phantom Gaussian model.** For a monodisperse Gaussian network with strand number concentration $\nu > 0$ and junction functionality $f > 2$, deformed with principal stretches $\lambda_1, \lambda_2, \lambda_3 > 0$ relative to the state of preparation, the elastic free energy density is

$$
F_{\mathrm{ph}}(\lambda_1, \lambda_2, \lambda_3) = G \sum_{\alpha=1}^3 \frac{\lambda_\alpha^2 - 1}{2},
$$

where the elastic modulus is $G = k T \nu$ in the affine network model and

$$
G = k T \nu\left(1 - \frac{2}{f}\right)
$$

in the perfect phantom network model.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Kolle, O. Ahanotu, A. Meeks et al., "On the mechanism of marine fouling-prevention performance of oil-containing silicone elastomers", *Scientific Reports* 12 (2022), 11799, <https://doi.org/10.1038/s41598-022-15553-4> (PMC9276722): Results, subsection "Applying Flory–Rehner theory to PDMS gel swelling" (isotropic affine Gaussian stretching energy $\frac{3}{2} N R T(J^{2/3} - 1 - \frac{2}{3}\ln J)$).
- S. Panyukov, "Theory of Flexible Polymer Networks: Elasticity and Heterogeneities", *Polymers* 12(4) (2020), 767, <https://doi.org/10.3390/polym12040767> (PMC7240557): Section "2. Phantom Networks", Eqs. (1) and (4) ($F_{\mathrm{ph}}$ and affine elastic modulus $G = k T \nu$), and Section "2.4. Combined Chain Model: Monodisperse Networks", Eq. (23) (perfect phantom elastic modulus $G = k T \nu(1 - 2/f)$).
- W. Hong, X. Zhao, J. Zhou and Z. Suo, "A theory of coupled diffusion and large deformation in polymeric gels", *Journal of the Mechanics and Physics of Solids* 56(5) (2008), 1779–1793, <https://doi.org/10.1016/j.jmps.2007.11.010>: Section 3, Eq. (21) ($W_s(F)$).

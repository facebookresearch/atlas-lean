# Gassmann's poroelastic fluid-substitution theorem

At low frequency, the bulk modulus of a fluid-saturated isotropic porous rock follows exactly from its dry-frame modulus, its mineral modulus, its porosity and the fluid modulus, and the shear modulus does not depend on the pore fluid.

Let a porous rock be macroscopically homogeneous and isotropic, with a solid frame made of a single homogeneous isotropic mineral of bulk modulus $K_0>0$. Let its pore space, of porosity $\phi\in(0,1)$, be connected. Let $K_{\mathrm{dry}}$ and $\mu_{\mathrm{dry}}$ be the bulk and shear moduli of the drained frame, with $0<K_{\mathrm{dry}}<K_0$. Fill the pores with an inviscid fluid of bulk modulus $0<K_{\mathrm{fl}}\le K_0$ and zero shear modulus. Assume quasi-static deformation that is slow enough for the pore pressure to equilibrate throughout the pore space, with no fluid flow across the boundary of the sample (undrained conditions), and assume linear elasticity of all constituents. Let $\rho_0>0$ be the density of the mineral grains and $\rho_{\mathrm{fl}}>0$ the density of the pore fluid. Define the Biot–Willis coefficient and the Biot modulus by

$$\alpha=1-\frac{K_{\mathrm{dry}}}{K_0},\qquad \frac1M=\frac{\phi}{K_{\mathrm{fl}}}+\frac{\alpha-\phi}{K_0}.$$

Then the undrained (saturated) moduli are

$$K_{\mathrm{sat}}=K_{\mathrm{dry}}+\alpha^2M=K_{\mathrm{dry}}+\frac{\left(1-K_{\mathrm{dry}}/K_0\right)^2}{\phi/K_{\mathrm{fl}}+(1-\phi)/K_0-K_{\mathrm{dry}}/K_0^2},\qquad \mu_{\mathrm{sat}}=\mu_{\mathrm{dry}}.$$

Equivalently,

$$\frac{K_{\mathrm{sat}}}{K_0-K_{\mathrm{sat}}}=\frac{K_{\mathrm{dry}}}{K_0-K_{\mathrm{dry}}}+\frac{K_{\mathrm{fl}}}{\phi\,(K_0-K_{\mathrm{fl}})}\quad\text{when}\quad K_{\mathrm{fl}}\ne K_0.$$

Moreover $K_{\mathrm{dry}}\le K_{\mathrm{sat}}\le K_0$. With bulk density $\rho_{\mathrm{sat}}=(1-\phi)\rho_0+\phi\rho_{\mathrm{fl}}$, the low-frequency saturated wave speeds are

$$V_P=\sqrt{\frac{K_{\mathrm{sat}}+\frac43\mu_{\mathrm{dry}}}{\rho_{\mathrm{sat}}}},\qquad V_S=\sqrt{\frac{\mu_{\mathrm{dry}}}{\rho_{\mathrm{sat}}}}.$$

## Depends on

- [Squared P-wave speed of an isotropic elastic solid](../p-and-s-wave-speeds/elastic-p-wave-speed-sq.md)
- [Squared S-wave speed of an isotropic elastic solid](../p-and-s-wave-speeds/elastic-s-wave-speed-sq.md)

## Proof depends on

None.

## Sources

- F. Gassmann, Über die Elastizität poröser Medien, *Vierteljahrsschrift der Naturforschenden Gesellschaft in Zürich* 96 (1951), pp. 1–23, credited for the formulas for $K_{\mathrm{sat}}$ and $\mu_{\mathrm{sat}}$, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.3, pp. 273–282 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.3, pp. 273–282, for the formulas for $K_{\mathrm{sat}}$ and $\mu_{\mathrm{sat}}$, the bounds on $K_{\mathrm{sat}}$ and the wave speeds (not read; unverified).

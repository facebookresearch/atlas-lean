# Neutral logarithmic wind profile and aerodynamic roughness length

**Theorem.** In a neutral constant-stress surface layer, Prandtl's mixing-length closure with $l = \kappa(z - d)$ makes the mean wind logarithmic, $\bar{u}(z) = (u_\ast/\kappa)\ln((z - d)/z_0)$, positive for $d + z_0 < z < z_s$, with friction velocity $u_\ast$, von Kármán constant $\kappa$ and roughness length $z_0$.

Let $u_\ast > 0$ be the friction velocity, defined by a height-independent downward kinematic momentum flux $-\overline{u'w'} = u_\ast^2$ in a surface layer $d < z < z_s$, with the mean wind $\bar{u}(z)$ aligned with that flux and $\partial\bar{u}/\partial z > 0$. Let $\kappa > 0$ be the von Kármán constant (empirically about $0.40$) and $d \ge 0$ the displacement height. Assume neutral stratification ($N^2 = 0$, so the [gradient Richardson number](gradient-richardson-number-and-eddy-diffusivity.md) vanishes) and the mixing-length closure

$$
-\overline{u'w'} = l^2\left(\frac{\partial\bar{u}}{\partial z}\right)^2, \qquad l = \kappa(z - d).
$$

**Statement.** Under these hypotheses $\partial\bar{u}/\partial z = u_\ast/(\kappa(z - d))$ on $(d, z_s)$, and there is a unique $z_0 > 0$, the aerodynamic roughness length, such that

$$
\bar{u}(z) = \frac{u_\ast}{\kappa}\ln\frac{z - d}{z_0}, \qquad d < z < z_s .
$$

On the whole layer this is a mathematical extrapolation that vanishes at $z = d + z_0$ when $d + z_0 < z_s$; the physical log layer is $d + z_0 < z < z_s$, assumed nonempty, where $\bar{u} > 0$ (in practice $z - d \gg z_0$). Equivalently, the closure is K-theory with eddy viscosity $K_m = \kappa u_\ast (z - d)$.

**Proof.** Taking the positive square root, $l\,\partial\bar{u}/\partial z = u_\ast$, so $\partial\bar{u}/\partial z = u_\ast/(\kappa(z - d))$; integrating gives $\bar{u} = (u_\ast/\kappa)\ln(z - d) + c$, and writing $c = -(u_\ast/\kappa)\ln z_0$ defines $z_0 = \exp(-\kappa c/u_\ast) > 0$ uniquely. Then $K_m\,\partial\bar{u}/\partial z = u_\ast^2$ gives the K-theory form.

Typical roughness lengths range from about $10^{-4}\ \mathrm{m}$ over calm sea to about $1\ \mathrm{m}$ over forests and cities.

## Depends on

- [Gradient Richardson number and eddy-diffusivity Prandtl relation](gradient-richardson-number-and-eddy-diffusivity.md)

## Proof depends on

- [Gradient Richardson number and eddy-diffusivity Prandtl relation](gradient-richardson-number-and-eddy-diffusivity.md)

## Sources

- R. B. Stull, An Introduction to Boundary Layer Meteorology, Kluwer Academic Publishers (1988), Sections 9.7.1–9.7.3, [DOI:10.1007/978-94-009-3027-8](https://doi.org/10.1007/978-94-009-3027-8)
- J. R. Garratt, The Atmospheric Boundary Layer, Cambridge University Press (1992), Chapter 3

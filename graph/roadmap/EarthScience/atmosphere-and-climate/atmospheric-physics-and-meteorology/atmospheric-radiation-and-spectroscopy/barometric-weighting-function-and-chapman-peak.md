# Barometric weighting function and unit-optical-depth weighting peak

**Theorem.** For an absorber whose density decays exponentially with scale height $H$ and column optical depth $\tau_s > 1$, the weighting function $W(z) = d\mathcal{T}/dz = (\tau_s/H)\exp(-z/H - \tau_s e^{-z/H})$ has its unique global maximum on $z \ge 0$ at unit optical depth, $z_\ast = H\ln\tau_s$; for $\tau_s \le 1$ it peaks at the surface.

Let $H > 0$ and $\tau_s > 0$. Take the absorption coefficient $k(z) = (\tau_s/H)\,e^{-z/H}$ for $z \ge 0$, as for a well-mixed absorber in an [isothermal atmosphere](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md) of scale height $H$. The vertical [optical depth](../../optical-depth-and-transmission/optical-depth.md) from $z$ to the top and the transmittance to space are

$$
\tau(z) = \int_z^{\infty} k(z')\,dz' = \tau_s e^{-z/H}, \qquad \mathcal{T}(z) = e^{-\tau(z)},
$$

so $\tau(0) = \tau_s$. The weighting function is $W(z) = d\mathcal{T}/dz = k(z)\,e^{-\tau(z)}$.

**Statement.** On $[0, \infty)$:

- $(\ln W)'(z) = (\tau(z) - 1)/H$;
- if $\tau_s > 1$, $W$ is strictly increasing on $[0, z_\ast]$ and strictly decreasing on $[z_\ast, \infty)$, with $z_\ast = H\ln\tau_s > 0$, $\tau(z_\ast) = 1$ and $W(z_\ast) = 1/(eH)$;
- if $\tau_s \le 1$, $W$ is strictly decreasing on $(0, \infty)$ and its maximum is at $z = 0$;
- the total atmospheric weight is $\int_0^{\infty} W\,dz = 1 - e^{-\tau_s}$, the column absorptance.

**Proof.** $\ln W = \ln(\tau_s/H) - z/H - \tau_s e^{-z/H}$; differentiate and use that $\tau(z) = \tau_s e^{-z/H}$ is strictly decreasing.

In a nonscattering atmosphere in local thermodynamic equilibrium, the radiance reaching space is the surface term $\mathcal{T}(0)\,I_{\mathrm{sfc}}$ plus $\int_0^\infty B(T(z))\,W(z)\,dz$. $W$ is a weight, not the emission contribution: the contribution $B(T(z))W(z)$ need not peak at $\tau = 1$. For $0 < \tau_s < \infty$ and positive emergent radiance, $1 - e^{-\tau_s}$ is the fraction of emergent radiance coming from the atmosphere exactly when the weighted-mean column Planck radiance $\int_0^\infty B\,W\,dz/(1 - e^{-\tau_s})$ equals the surface intensity $I_{\mathrm{sfc}}$; equal radiance at every height, as for an isothermal column over a black surface at the same temperature, is sufficient but not necessary. For sunlight entering at zenith angle $\theta_0$ with $\mu = \cos\theta_0 > 0$, the deposition profile $k(z)\,e^{-\tau(z)/\mu}$ peaks where $\tau(z) = \mu$ if $\tau_s > \mu$, and at $z = 0$ if $\tau_s \le \mu$: the Chapman layer.

## Depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)

## Proof depends on

- [Optical depth of an absorbing layer](../../optical-depth-and-transmission/optical-depth.md)
- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)

## Sources

- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Sections 8.2.3 and 8.3.2
- R. M. Goody and Y. L. Yung, Atmospheric Radiation: Theoretical Basis, 2nd ed., Oxford University Press (1989), Section 6.3.1, [DOI:10.1093/oso/9780195051346.001.0001](https://doi.org/10.1093/oso/9780195051346.001.0001)
- D. G. Andrews, An Introduction to Atmospheric Physics, 2nd ed., Cambridge University Press (2010), Section 3.4, [DOI:10.1017/CBO9780511800788](https://doi.org/10.1017/CBO9780511800788)

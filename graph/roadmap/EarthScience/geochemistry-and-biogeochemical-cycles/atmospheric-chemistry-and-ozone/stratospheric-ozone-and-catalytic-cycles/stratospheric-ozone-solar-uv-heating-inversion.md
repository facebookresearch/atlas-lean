# Stratospheric thermal inversion from ozone UV radiative equilibrium

If ozone's shortwave heating $Q$ is balanced locally by longwave cooling linearized as $c_p\alpha(T - T_e)$, then $T = T_e + Q/(c_p\alpha)$; where the ozone mixing ratio does not decrease with height and the overhead optical depth is finite, $T$ increases strictly with height, giving the stratospheric inversion and $N^2 > g^2/(c_pT)$.

**Setting.** Consider a horizontally uniform, plane-parallel, dry ideal-gas atmosphere in hydrostatic balance and radiative equilibrium on a height interval $I$, with no dynamical heating. Model longwave cooling (mostly by $\mathrm{CO_2}$) as Newtonian relaxation, $c_p\alpha(T - T_e)$ per unit mass, with constant specific heat $c_p > 0$, relaxation rate $\alpha > 0$ and reference temperature $T_e > 0$ (the temperature without ozone heating). For the heating, take a single absorbing wavelength with ozone cross section $\sigma_3 > 0$; a beam-normal incident energy flux $S > 0$ at the top of the atmosphere (if $S$ instead denotes the horizontal irradiance, replace $S$ by $S/\mu_0$ below); solar zenith cosine $\mu_0 \in (0, 1]$; continuous air number density $n_a > 0$; mean molecular mass of air $m_a > 0$; continuously differentiable ozone volume mixing ratio $C > 0$; ozone number density $n_3 = Cn_a$; and finite overhead ozone optical depth $\tau_3(z) = \sigma_3\int_z^\infty n_3\,dz' < \infty$. Assume all absorbed energy becomes local heat. The heating rate per unit mass is then

$$
Q(z) = \frac{\sigma_3 S\,n_3(z)\,e^{-\tau_3(z)/\mu_0}}{m_a n_a(z)} = \frac{\sigma_3 S}{m_a}\,C(z)\,e^{-\tau_3(z)/\mu_0}.
$$

**Theorem.** Radiative equilibrium $Q = c_p\alpha(T - T_e)$ gives $T(z) = T_e + Q(z)/(c_p\alpha)$ and

$$
\frac{dT}{dz} = \frac{1}{c_p\alpha}\frac{dQ}{dz} = \frac{\sigma_3 S\,e^{-\tau_3/\mu_0}}{c_p\alpha\,m_a}\left(\frac{dC}{dz} + \frac{\sigma_3\,n_3\,C}{\mu_0}\right).
$$

Consequently, at every height of $I$ where $dC/dz \ge 0$, $dT/dz > 0$ (a temperature inversion), and there the squared buoyancy frequency of the dry atmosphere,

$$
N^2 = \frac{g}{\theta}\frac{d\theta}{dz} = \frac{g}{T}\left(\frac{dT}{dz} + \frac{g}{c_p}\right),
$$

satisfies $N^2 > g^2/(c_pT) > 0$, where $g > 0$ is the gravitational acceleration and $\theta$ the potential temperature.

*Proof.* Solve the balance for $T$ and differentiate. Since $\tau_3$ is finite and $n_3$ continuous, $d\tau_3/dz = -\sigma_3n_3$, and the product rule gives $dQ/dz = (\sigma_3S/m_a)e^{-\tau_3/\mu_0}\left(C' + C\sigma_3n_3/\mu_0\right)$, whose second bracketed term and prefactor are strictly positive. Hence $C' \ge 0$ forces $dT/dz > 0$. For $N^2$: the potential temperature is $\theta = T(p_{\mathrm{ref}}/p)^{R/c_p}$, so $\theta'/\theta = T'/T - (R/c_p)\,p'/p$; hydrostatic balance with the ideal-gas density $\rho = p/(RT)$ gives $p'/p = -g/(RT)$, hence $\theta'/\theta = (T' + g/c_p)/T$. The buoyancy frequency of a parcel displaced in a locally linear $\theta$ profile is $N^2 = g\theta'/\theta$, and $T' > 0$ gives $N^2 > g^2/(c_pT)$.

So the inverted layer is more stable than an isothermal layer at the same local temperature. Above the tropopause the observed ozone mixing ratio rises with height into the middle stratosphere, so in this model the absorbed ultraviolet heating per unit mass, and the temperature, rise with height, unlike in the troposphere. A height where $C' + \sigma_3n_3C/\mu_0$ changes sign from positive to negative is a local maximum of heating per unit mass in the model (a zero without that sign change is only a stationary point); the model contains no altitude scale that fixes this height, and the observed stratopause near $50\,\mathrm{km}$, above which temperature falls into the mesosphere, is an observational fact rather than a consequence of the theorem. Newtonian cooling with one $\alpha$ and one absorbing wavelength are idealizations; real heating integrates over the Hartley and Huggins bands.

## Depends on

- [Optical depth of an absorbing layer](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md)
- [Potential temperature is conserved along a Poisson adiabat](../../../atmosphere-and-climate/potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md)
- [Acceleration of a displaced parcel is minus N² times its displacement](../../../atmosphere-and-climate/static-stability-of-a-dry-atmosphere/static-stability-oscillator.md)

## Proof depends on

- [Optical depth of an absorbing layer](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md)
- [Density from the ideal-gas law](../../../atmosphere-and-climate/potential-temperature-and-poisson-s-relation/ideal-gas-density.md)
- [Potential temperature is conserved along a Poisson adiabat](../../../atmosphere-and-climate/potential-temperature-and-poisson-s-relation/potential-temperature-const-of-poisson.md)
- [Acceleration of a displaced parcel is minus N² times its displacement](../../../atmosphere-and-climate/static-stability-of-a-dry-atmosphere/static-stability-oscillator.md)

## Sources

- D. G. Andrews, An Introduction to Atmospheric Physics, 2nd ed., Cambridge University Press (2010), Section 3.6, [DOI:10.1017/CBO9780511800788](https://doi.org/10.1017/CBO9780511800788)
- G. Brasseur and S. Solomon, Aeronomy of the Middle Atmosphere, 3rd ed., Springer (2005), Sections 4.4 and 4.6, [DOI:10.1007/1-4020-3824-0](https://doi.org/10.1007/1-4020-3824-0)

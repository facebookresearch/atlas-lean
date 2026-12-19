# Air–sea gas transfer velocity and Schmidt-number scaling

The bulk air–sea flux of a sparingly soluble gas is defined as $F = k_w(C_w - K_0p_a)$, positive from ocean to air; a widely used empirical fit at intermediate wind speeds takes a transfer velocity that scales with the square of the 10 m wind speed and the inverse square root of the Schmidt number normalized to 660.

Let $C_w$ ($\mathrm{mol\,m^{-3}}$) be the dissolved concentration at the sea surface, $p_a$ (Pa) the partial pressure of the gas in the overlying air, and $K_0(T, S) > 0$ its solubility, so that $C_{\mathrm{sat}} = K_0p_a$ is the Henry's-law saturation concentration. The bulk flux is defined as

$$
F = k_w\left(C_w - K_0p_a\right)
$$

with a gas transfer velocity $k_w \ge 0$. Let $U_{10} \ge 0$ be the wind speed at 10 m and $\mathrm{Sc} = \nu/D_g > 0$ the Schmidt number (kinematic viscosity of seawater over the molecular diffusivity of the gas). Wanninkhof's 2014 quadratic parameterization, an empirical fit for intermediate wind speeds, is

$$
k_w = c_w\left\langle U_{10}^2\right\rangle\left(\frac{\mathrm{Sc}}{660}\right)^{-1/2}, \qquad c_w = 0.251\ \mathrm{cm\,h^{-1}}\ \text{per}\ (\mathrm{m\,s^{-1}})^2,
$$

where $\langle U_{10}^2\rangle$ is the mean of the squared wind speed over the averaging period (not the square of the mean wind), 660 is the Schmidt number of carbon dioxide in seawater at $20\ ^\circ\mathrm{C}$, and the exponent $-1/2$ describes wavy, not smooth, surfaces.

For a gas without reactions or interior sources in a mixed layer of fixed depth $h > 0$, uniform concentration $C$, and constant $k_w > 0$ and $C_{\mathrm{sat}}$ (an atmosphere large enough that $p_a$ stays fixed), the budget $h\,dC/dt = -k_w(C - C_{\mathrm{sat}})$ makes $C - C_{\mathrm{sat}}$ decay as $e^{-k_wt/h}$, with equilibration time $\tau_{\mathrm{eq}} = h/k_w$. For example, a steady $U_{10} = 7\ \mathrm{m\,s^{-1}}$ and $\mathrm{Sc} = 660$ give $k_w \approx 12.3\ \mathrm{cm\,h^{-1}} \approx 2.95\ \mathrm{m}$ per day, so $\tau_{\mathrm{eq}} \approx 17$ days for $h = 50\ \mathrm{m}$. Carbon dioxide equilibrates more slowly because of carbonate chemistry, which this formula omits.

## Depends on

- [The air–water disequilibrium satisfies a linear first-order equation](../../../../Chemistry/solutions-and-aqueous-equilibria/air-water-gas-exchange/air-water-difference-ode.md)
- [Doubling the partial pressure doubles the dissolved concentration](../../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/henry-doubling.md)

## Proof depends on

None.

## Sources

- R. Wanninkhof, Relationship between wind speed and gas exchange over the ocean revisited, Limnol. Oceanogr. Methods 12 (2014), 351–362, [DOI:10.4319/lom.2014.12.351](https://doi.org/10.4319/lom.2014.12.351)
- J. L. Sarmiento and N. Gruber, Ocean Biogeochemical Dynamics, Princeton University Press (2006), Section 3.3

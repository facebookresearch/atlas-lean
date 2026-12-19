# Pressure profile of a constant-lapse-rate hydrostatic atmosphere

**Theorem.** A hydrostatic ideal-gas layer whose temperature falls linearly, $T(z) = T_0 - \Gamma z$, has the power-law pressure profile $p(z) = p_0 (1 - \Gamma z/T_0)^{g/(R_d \Gamma)}$ when $\Gamma \ne 0$; at each fixed height this tends to the isothermal exponential as $\Gamma \to 0$.

Let $p_0, T_0, g, R_d > 0$ be constants and $\Gamma \in \mathbb{R}$ the constant lapse rate. Set $z_{\max} = T_0/\Gamma$ if $\Gamma > 0$ and $z_{\max} = +\infty$ if $\Gamma \le 0$, so that $T(z) = T_0 - \Gamma z > 0$ exactly for $z \in [0, z_{\max})$ on the half-line $z \ge 0$. Let $p : [0, z_{\max}) \to (0, \infty)$ be differentiable and satisfy hydrostatic balance with the [ideal-gas density](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md) $\rho = p/(R_d T)$:

$$
\frac{dp}{dz} = -\frac{g\,p(z)}{R_d\,(T_0 - \Gamma z)}, \qquad p(0) = p_0.
$$

Under these hypotheses the initial-value problem has exactly one solution on $[0, z_{\max})$. For $\Gamma \ne 0$ it is

$$
p(z) = p_0 \left(1 - \frac{\Gamma z}{T_0}\right)^{g/(R_d \Gamma)} = p_0 \left(\frac{T(z)}{T_0}\right)^{g/(R_d \Gamma)},
$$

and for $\Gamma = 0$ it is the [isothermal profile](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md) $p(z) = p_0 \exp(-g z/(R_d T_0))$. In every case $p$ is positive and strictly decreasing on $[0, z_{\max})$. For $\Gamma > 0$ the exponent $g/(R_d\Gamma)$ is positive and $p(z) \to 0$ as $z \to z_{\max}$. For each fixed $z > 0$ and all sufficiently small $|\Gamma| \ne 0$ (so that $\Gamma z < T_0$), the power-law value tends to $p_0 \exp(-g z/(R_d T_0))$ as $\Gamma \to 0$; at $z = 0$ every profile equals $p_0$.

**Proof.** The equation is linear, $p' = a(z)\,p$ with $a(z) = -g/(R_d T(z))$ continuous and negative on $[0, z_{\max})$, so its unique solution is $p_0 \exp\int_0^z a$, positive and strictly decreasing. For $\Gamma \ne 0$, $\int_0^z a = (g/(R_d\Gamma)) \ln(T(z)/T_0)$. For the limit, $(g/(R_d\Gamma))\ln(1 - \Gamma z/T_0) \to -g z/(R_d T_0)$ because $\ln(1 + x)/x \to 1$ as $x \to 0$.

The dry adiabatic case $\Gamma = g/c_p$ gives the exponent $c_p/R_d$, i.e. Poisson's relation $T/T_0 = (p/p_0)^{R_d/c_p}$. A negative $\Gamma$ describes an inversion layer, valid at every $z \ge 0$. Standard-atmosphere tables use the same two branches, the power law for nonzero lapse rate and the exponential for isothermal layers.

## Depends on

- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)
- [Density from the ideal-gas law](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Proof depends on

- [Hydrostatic isothermal atmosphere and its scale height](../../isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)
- [Density from the ideal-gas law](../../potential-temperature-and-poisson-s-relation/ideal-gas-density.md)

## Sources

- C. F. Bohren and B. A. Albrecht, Atmospheric Thermodynamics, Oxford University Press (1998), Section 2.5, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041)
- U.S. Standard Atmosphere, 1976, U.S. Government Printing Office, Washington, D.C. (1976), Part 1, Eqs. (33a) (nonzero lapse rate) and (33b) (zero lapse rate)

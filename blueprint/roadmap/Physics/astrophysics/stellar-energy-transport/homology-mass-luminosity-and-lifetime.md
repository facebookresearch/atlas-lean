# Homology mass–luminosity relation and main-sequence lifetimes

For homologous radiative stars of ideal gas with constant opacity, luminosity scales as $\mu^4M^3/\kappa$, independent of radius and of how the energy is generated; burning a fixed fraction of the mass then gives a main-sequence lifetime proportional to $\kappa/(\mu^4M^2)$.

Two stars, $i = 1, 2$, have masses $M_i > 0$, radii $R_i > 0$, constant mean molecular weights $\mu_i > 0$ and constant opacities $\kappa_i > 0$. In the mass variable $x = m/M_i \in [0, 1]$ each has radius $r_i(x)$, pressure $P_i(x)$, density $\rho_i(x)$, temperature $T_i(x)$ and luminosity $l_i(x)$, with:

- regular centre and surface: $r_i$ is continuous and strictly increasing on $[0, 1]$ with $r_i(0) = 0$ and $r_i(1) = R_i$, and $\rho_i, T_i > 0$ on $(0, 1)$;
- zero surface pressure: $P_i$ is continuous on $[0, 1]$, continuously differentiable on $(0, 1)$, and $P_i(1) = 0$;
- mass conservation and hydrostatic equilibrium on $(0, 1)$: $dr_i/dx = M_i/(4\pi r_i^2\rho_i)$ and $dP_i/dx = -GM_i^2x/(4\pi r_i^4)$;
- ideal gas, $P_i = \mathcal R\rho_iT_i/\mu_i$, on $(0, 1)$;
- radiative diffusion on $(0, 1)$, with $l_i$ continuous and positive on $(0, 1]$ and surface luminosity $L_i = l_i(1)$:

    $$
    \frac{d(T_i^4)}{dx} = -\frac{3M_i\kappa_i\,l_i}{16\pi^2ac\,r_i^4}.
    $$

The stars are homologous: $r_2(x)/r_1(x) = R_2/R_1$ for every $x \in (0, 1]$. The page assumes that the gravitational constant $G$, the gas constant $\mathcal R$, the radiation constant $a$ and the speed of light $c$ are positive for these equations.

**Theorem.**

1. For every $x \in (0, 1)$: $\rho_2/\rho_1 = (M_2/M_1)(R_2/R_1)^{-3}$, $P_2/P_1 = (M_2/M_1)^2(R_2/R_1)^{-4}$, $T_2/T_1 = (\mu_2/\mu_1)(M_2/M_1)(R_2/R_1)^{-1}$, and $l_2/l_1$ is constant on $(0, 1)$; by continuity at $x = 1$ it equals $L_2/L_1$, and

    $$
    \frac{L_2}{L_1} = \Big(\frac{\mu_2}{\mu_1}\Big)^4\Big(\frac{M_2}{M_1}\Big)^3\Big(\frac{\kappa_2}{\kappa_1}\Big)^{-1}.
    $$

2. If each star radiates at constant luminosity while converting a fixed fraction $f$ of its mass with a fixed energy release $q$ per unit mass, its lifetime is $\tau_i = fqM_i/L_i$, and

    $$
    \frac{\tau_2}{\tau_1} = \Big(\frac{\mu_1}{\mu_2}\Big)^4\Big(\frac{M_2}{M_1}\Big)^{-2}\frac{\kappa_2}{\kappa_1}.
    $$

    The page assumes $f, q > 0$ for this ratio.

The ratios are stated on the open interval: at $x=0$ both radii vanish, and at $x=1$ both pressures vanish, so those ratios would be $0/0$ at the respective endpoints. Within these assumptions the lifetime falls as $M^{-2}$ at fixed composition and opacity.

## Remarks

**The source's claims beyond the statement above.** Pols, Section 7.4.1, after Eq. (7.32): "Note, however, that the simple mass-luminosity relation (7.32) depends on the assumption of constant opacity. If we assume a Kramers opacity law, the mass-luminosity also depends (weakly) on the radius. It is left as an exercise to show that, in this case $L \propto \mu^{7.5} M^{5.5} / R^{0.5}$. (7.33)"

Pols leaves the positivity of $G$, $\mathcal R$, $a$ and $c$ implicit, and the fuel fraction $f$ and energy release $q$ do not appear in his Section 7.4.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating $r_2 = (R_2/R_1)r_1$ in mass conservation gives the density ratio. Hydrostatic equilibrium and homology give $dP_2/dx = (M_2/M_1)^2(R_2/R_1)^{-4}\,dP_1/dx$ on $(0, 1)$; integrating from $x$ to $1$ with $P_1(1) = P_2(1) = 0$ gives the pressure ratio (without the surface condition the two pressures could differ by a constant). The ideal-gas law then gives the temperature ratio, a constant $c_T$. Since $T_2^4 = c_T^4T_1^4$, the diffusion equations give $l_2/l_1 = c_T^4(M_1/M_2)(\kappa_1/\kappa_2)(R_2/R_1)^4$ on $(0, 1)$, which simplifies to the stated ratio; continuity of $l_i$ at $x = 1$ carries it to $L_2/L_1$. Part 2 divides $fqM_i$ by $L_i$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 7–8](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf), Section 7.4: Eq. (7.20) (density ratio), Eqs. (7.23)–(7.24) (pressure ratio, with the integration constant set to zero because $P \to 0$ at the surface of both stars) and Eqs. (7.28)–(7.33) (temperature ratio and mass–luminosity relation).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), session 14 (scaling laws) and session 17 (evolution of stars of low, intermediate and high mass).

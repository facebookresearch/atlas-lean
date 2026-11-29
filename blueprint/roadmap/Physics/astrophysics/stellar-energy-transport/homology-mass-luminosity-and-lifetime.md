# Homology mass–luminosity relation and main-sequence lifetimes

For homologous radiative stars of ideal gas with constant opacity, luminosity scales as $\mu^4M^3/\kappa$, independent of radius and of how the energy is generated; burning a fixed fraction of the mass then gives a main-sequence lifetime proportional to $\kappa/(\mu^4M^2)$.

Two stars, $i = 1, 2$, with masses $M_i$, radii $R_i$, constant mean molecular weights $\mu_i$ and constant opacities $\kappa_i$, are in hydrostatic equilibrium, consist of ideal gas ($P = \mathcal R\rho T/\mu$) and carry all energy by radiative diffusion,

$$
\frac{dT}{dm} = -\frac{3\kappa\,l}{64\pi^2ac\,r^4T^3}.
$$

They are homologous: in the variable $x = m/M \in [0, 1]$, $r_2(x)/r_1(x) = R_2/R_1$ for every $x$.

**Theorem.**

1. At homologous points $P_2/P_1 = (M_2/M_1)^2(R_2/R_1)^{-4}$, $T_2/T_1 = (\mu_2/\mu_1)(M_2/M_1)(R_2/R_1)^{-1}$ and

$$
\frac{L_2}{L_1} = \Big(\frac{\mu_2}{\mu_1}\Big)^4\Big(\frac{M_2}{M_1}\Big)^3\Big(\frac{\kappa_2}{\kappa_1}\Big)^{-1}.
$$

2. If each star radiates at constant luminosity while converting a fixed fraction $f$ of its mass with a fixed energy release $q$ per unit mass, its lifetime is $\tau_i = fqM_i/L_i$, and

$$
\frac{\tau_2}{\tau_1} = \Big(\frac{\mu_1}{\mu_2}\Big)^4\Big(\frac{M_2}{M_1}\Big)^{-2}\frac{\kappa_2}{\kappa_1}.
$$

Homology is a strong assumption that real stellar sequences only approximate; with a Kramers opacity the luminosity picks up a weak radius dependence, $L \propto \mu^{7.5}M^{5.5}R^{-0.5}$. Within these assumptions the lifetime falls as $M^{-2}$ at fixed composition and opacity.

## Depends on

None.

## Proof depends on

None.

## Expansion

Homology of $r(x)$ and hydrostatic equilibrium $dP/dm = -Gm/(4\pi r^4)$ integrated inward from $P = 0$ give the pressure ratio; the ideal-gas law with $\rho \propto M/R^3$ at homologous points gives the temperature ratio. The diffusion equation, written in $x$, gives $l \propto r^4T^4/(\kappa M)$ at homologous points, and substituting the temperature ratio eliminates $R$. Part 2 divides $fqM$ by $L$.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 7–8](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter7-8.pdf), Section 7.4, Eqs. (7.28)–(7.33).
- MIT OpenCourseWare, 8.284 *Modern Astrophysics*, Spring 2006, [readings by session](https://ocw.mit.edu/courses/8-284-modern-astrophysics-spring-2006/pages/readings/), session 14 (scaling laws) and session 17 (evolution of stars of low, intermediate and high mass).

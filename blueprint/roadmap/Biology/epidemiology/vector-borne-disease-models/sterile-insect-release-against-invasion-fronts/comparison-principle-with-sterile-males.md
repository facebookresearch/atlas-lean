# Comparison principle with sterile males

When sterile males are present, the reaction-diffusion model of a mosquito population is no longer cooperative, so the usual comparison principle for cooperative systems does not apply directly. This page asks whether solutions computed with different sterile-male densities can still be ordered.

**Model.** On $x\in\mathbb R$ and for $t > 0$, let $E$ be the aquatic stage, $F$ adult females and $M$ fertile adult males. Let $M_s(t,x)\ge0$ be a given sterile-male density, locally integrable on $(0,\infty)\times\mathbb R$. The triple $(E,F,M)$ satisfies

$$\partial_tE = \beta F\Big(1 - \frac EK\Big) - (\nu_E + \mu_E)E, \qquad \partial_tF - D\partial_{xx}F = r\nu_EE\,\frac{M}{M + \gamma M_s} - \mu_FF, \qquad \partial_tM - D\partial_{xx}M = (1-r)\nu_EE - \mu_MM,$$

with birth rate $\beta$, carrying capacity $K$, emergence rate $\nu_E$, death rates $\mu_E,\mu_F,\mu_M$, female fraction $r\in(0,1)$, diffusion $D$, and competitiveness $\gamma$ of sterile males. The system is studied in the subset $\{E\le K\}$ of the positive cone: all triples below take values with $E\ge0$, $F\ge0$, $M\ge0$ and $E\le K$. This subset is invariant in time, and on it the system is cooperative when $M_s = 0$.

A **sub-solution** with $M_s$ is such a triple that satisfies each of the three equations with the left side less than or equal to the right side. A **super-solution** with $M_s$ is such a triple that satisfies each equation with the left side greater than or equal to the right side. Here $M_s^1$ and $M_s^2$ are two given sterile-male densities of the kind above, called release rates in the statement. One triple is below another when each of its components is less than or equal to the matching component at every $x\in\mathbb R$. It starts below when this holds at $t=0$, and it stays below when this holds for all $t > 0$.

**Theorem.** (Comparison principle.) Although the system is not cooperative once $M_s > 0$, ordered release rates $0\le M_s^2\le M_s^1$ preserve order: a sub-solution with $M_s^1$ that starts below a super-solution with $M_s^2$ stays below it.

## Expansion

The sterile males make the female recruitment term decreasing in $M_s$, which breaks cooperativity, but monotonicity in the control is enough for a comparison principle.

## Sources

- Alexis Léculier, Nga Nguyen, "A control strategy for Sterile Insect Techniques using exponentially decreasing releases to avoid the hair-trigger effect", arXiv (2022). Section 3.2, Theorem 7. <https://doi.org/10.48550/arXiv.2211.07701>. Published version: Mathematical Modelling of Natural Phenomena 18 (2023), article 25, <https://doi.org/10.1051/mmnp/2023018>; the locator refers to the arXiv version.

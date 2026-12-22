# Cohesive saturation concentration and two-state critical aggregation threshold

In ideal equilibrium aggregation theory, unfrustrated short-range cohesive assembly saturates at $\phi_s = e^{-\beta\epsilon_0}$, while a two-state self-limiting assembly model with optimal aggregate size $n^*$ and per-subunit energy $\epsilon^* = \epsilon(n^*) < 0$ exhibits a critical aggregation concentration $\phi^* \approx e^{\beta\epsilon^*} / (n^*)^{1/n^*}$.

**Theorem (Hagan–Grason ideal aggregation thresholds).** Fix inverse thermal energy $\beta = (k_B T)^{-1} > 0$, total subunit volume fraction $\Phi > 0$, free monomer fraction $\phi_1 > 0$, and per-subunit interaction free energy $\epsilon(n)$ normalized so that $\epsilon(1) = 0$, governed by the law of mass action $\phi_n = n (\phi_1 e^{-\beta \epsilon(n)})^n$.

**1. (Saturation concentration of unfrustrated short-range cohesive assembly.)** For $d$-dimensional short-range cohesive aggregation $\epsilon(n) = -\epsilon_0 + \Delta_0 n^{-1/d}$ ($\epsilon_0 > 0, \Delta_0 > 0$), the monomer concentration is bounded above by the saturation concentration (Hagan and Grason 2021, Section II.A.2, Eqs. (6)–(7))

$$
\phi_s \equiv e^{-\beta \epsilon_0},
$$

above which (for $d > 1$) excess subunits phase-separate into unlimited bulk.

**2. (Two-state critical aggregation concentration for finite aggregates.)** In the two-state model retaining only monomers ($n = 1$) and optimal aggregates of finite size $n^* > 1$ with per-subunit energy $\epsilon^* \equiv \epsilon(n^*) < 0$, defining the **critical aggregation concentration** (Hagan and Grason 2021, Section II.B.1, Eqs. (10)–(11))

$$
\phi^* \equiv \bigl[n^* e^{-n^* \beta \epsilon^*}\bigr]^{-1/(n^* - 1)} \approx \frac{e^{\beta \epsilon^*}}{(n^*)^{1/n^*}}
$$

yields the equation of state

$$
\frac{\Phi}{\phi^*} = \frac{\phi_1}{\phi^*} + \left(\frac{\phi_1}{\phi^*}\right)^{n^*},
$$

crossing over from monomer dominance ($\phi_1 \approx \Phi$ for $\Phi \ll \phi^*$) to aggregate dominance ($\phi_{n^*} \approx \Phi$ for $\Phi \gg \phi^*$).

## Depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)

## Proof depends on

- [Geometrically frustrated self-assembly free-energy density](geometrically-frustrated-assembly-free-energy-density.md)
- [Runaway coarsening without frustration (hypothesis-removal check)](unfrustrated-coarsening-hypothesis-removal-check.md)

## Sources

- M. F. Hagan and G. M. Grason, "Equilibrium mechanisms of self-limiting assembly", *Reviews of Modern Physics* 93 (2021), 025008, Section II.A.2 Eqs. (6)–(7) and Section II.B.1 Eqs. (10)–(11), [doi:10.1103/RevModPhys.93.025008](https://doi.org/10.1103/RevModPhys.93.025008).

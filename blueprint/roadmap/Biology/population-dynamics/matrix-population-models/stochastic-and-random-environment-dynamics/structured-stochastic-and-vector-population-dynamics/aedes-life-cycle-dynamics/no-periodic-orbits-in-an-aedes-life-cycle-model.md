# No periodic orbits in an Aedes life-cycle model

This page concerns a two-stage *Aedes aegypti* life-cycle model in which egg laying is limited by the carrying capacity of breeding sites. It asks whether the autonomous model can, by itself, produce periodic oscillations of mosquito abundance inside the biologically meaningful region.

**Model.** Let $m(t)$ be the adult female *Aedes aegypti* population and $p(t)$ the pre-adult (aquatic) population, limited by the carrying capacity $C$ of breeding sites:

$$\frac{dm}{dt}=\kappa\zeta\chi\omega\,p-\epsilon m,\qquad \frac{dp}{dt}=\phi\,m\,\psi\Bigl(\frac pC\Bigr)-(\pi+\omega)p ,$$

where $\phi$ is the oviposition rate at low density, $\psi$ is a continuously differentiable saturation function with $\psi'<0$ on $(0,1)$ (the source assumes only continuity and monotonicity, but its proof of Theorem 3 uses $\psi'<0$), $\psi([0,1])\subset[0,1]$, $\psi(0)=1$, $\psi(1)=0$, $\omega$ the maturation rate of immatures, $\pi$ their death rate, $\chi$ and $\zeta$ the fractions passing from larva to pupa and from pupa to adult, $\kappa$ the female fraction, and $\epsilon$ the adult death rate. The biological region is $\Omega=\{m\ge0,\ 0\le p\le C\}$.

**Basic offspring number.**

$$R_M=\frac{\kappa\omega\zeta\chi\phi}{\epsilon(\pi+\omega)} ,$$

the expected number of adult females produced by one female over her lifetime at low density.

**Theorem.** For every $R_M>0$ the system has no periodic orbit in $\Omega$.

Hence seasonal oscillations of mosquito abundance, and of dengue outbreaks, cannot arise from the intrinsic life-cycle dynamics: they must be driven by seasonally varying parameters, temperature acting on the entomological rates and rainfall on the hatchery capacity $C$.

## Expansion

Periodic orbits are excluded by the Bendixson criterion: the divergence $-\epsilon+\frac{\phi m}{C}\psi'(p/C)-(\pi+\omega)$ is strictly negative on $\Omega$.

## Sources

- Emilene Pliego Pliego, Jorge Velázquez-Castro, Andrés Fraguela Collar, "Seasonality on the life cycle of Aedes aegypti mosquito and its statistical relation with dengue outbreaks", Applied Mathematical Modelling 50 (2017), 484–496, <https://doi.org/10.1016/j.apm.2017.06.003>. Published version of arXiv:1605.06430, cited next; locators there refer to the arXiv version.
- E. Pliego Pliego, J. Velázquez-Castro, A. Fraguela-Collar, "Seasonality on the life cycle of Aedes aegypti mosquito and its effects on dengue outbreaks", arXiv:1605.06430 (2016), Section 5 (Existence of periodic solutions), Theorem 3. <https://doi.org/10.48550/arXiv.1605.06430>

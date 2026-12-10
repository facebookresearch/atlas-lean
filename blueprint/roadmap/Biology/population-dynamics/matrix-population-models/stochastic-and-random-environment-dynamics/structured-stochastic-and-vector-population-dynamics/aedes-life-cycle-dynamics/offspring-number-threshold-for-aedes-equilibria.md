# Offspring-number threshold for Aedes equilibria

This page concerns a two-stage *Aedes aegypti* life-cycle model and its basic offspring number $R_M$. It asks which equilibria the model has in the biological region, and how their local stability depends on whether $R_M$ is below or above one.

**Model.** Let $m(t)$ be the adult female *Aedes aegypti* population and $p(t)$ the pre-adult (aquatic) population, limited by the carrying capacity $C$ of breeding sites:

$$\frac{dm}{dt}=\kappa\zeta\chi\omega\,p-\epsilon m,\qquad \frac{dp}{dt}=\phi\,m\,\psi\Bigl(\frac pC\Bigr)-(\pi+\omega)p ,$$

where $\phi$ is the oviposition rate at low density, $\psi$ is a continuously differentiable saturation function with $\psi'<0$ on $(0,1)$ (the source assumes only continuity and monotonicity, but its proof of Theorem 2 uses $\psi'<0$), $\psi([0,1])\subset[0,1]$, $\psi(0)=1$, $\psi(1)=0$, $\omega$ the maturation rate of immatures, $\pi$ their death rate, $\chi$ and $\zeta$ the fractions passing from larva to pupa and from pupa to adult, $\kappa$ the female fraction, and $\epsilon$ the adult death rate. The biological region is $\Omega=\{m\ge0,\ 0\le p\le C\}$.

**Basic offspring number.**

$$R_M=\frac{\kappa\omega\zeta\chi\phi}{\epsilon(\pi+\omega)} ,$$

the expected number of adult females produced by one female over her lifetime at low density: $\phi/\epsilon$ eggs, each maturing with probability $\omega/(\pi+\omega)$ and becoming an adult female with probability $\kappa\zeta\chi$.

**Theorem.**

1. If $0<R_M<1$, the only equilibrium in $\Omega$ is $(0,0)$, a locally asymptotically stable node (mosquito extinction).
2. If $R_M>1$, $(0,0)$ is a saddle and there is a unique positive equilibrium $(\tilde m,\tilde p)$, a locally asymptotically stable node, determined by

$$\psi\Bigl(\frac{\tilde p}{C}\Bigr)=\frac1{R_M},\qquad \tilde m=\frac{\kappa\omega\zeta\chi\,\tilde p}{\epsilon}.$$

## Expansion

Setting $\dot m=\dot p=0$ gives $\tilde m=\kappa\zeta\chi\omega\tilde p/\epsilon$ and $\psi(\tilde p/C)=1/R_M$, which has a solution in $(0,C)$ iff $R_M>1$ by monotonicity of $\psi$; the Jacobian at the origin has determinant $\epsilon(\pi+\omega)(1-R_M)$, giving the saddle/node dichotomy.

## Sources

- Emilene Pliego Pliego, Jorge Velázquez-Castro, Andrés Fraguela Collar, "Seasonality on the life cycle of Aedes aegypti mosquito and its statistical relation with dengue outbreaks", Applied Mathematical Modelling 50 (2017), 484–496, <https://doi.org/10.1016/j.apm.2017.06.003>. Published version of arXiv:1605.06430, cited next; locators there refer to the arXiv version.
- E. Pliego Pliego, J. Velázquez-Castro, A. Fraguela-Collar, "Seasonality on the life cycle of Aedes aegypti mosquito and its effects on dengue outbreaks", arXiv:1605.06430 (2016), Section 3 (Analysis of the model), Theorem 2. <https://doi.org/10.48550/arXiv.1605.06430>

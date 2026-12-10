# Positive invariance in an Aedes life-cycle model

This page concerns a two-stage model of adult female and pre-adult *Aedes aegypti* populations, in which egg laying is limited by the carrying capacity of breeding sites. It asks whether solutions that start with non-negative populations, not both zero, stay positive and stay in the biologically meaningful region.

**Model.** Let $m(t)$ be the adult female *Aedes aegypti* population and $p(t)$ the pre-adult (aquatic) population, limited by the carrying capacity $C$ of breeding sites:

$$\frac{dm}{dt}=\kappa\zeta\chi\omega\,p-\epsilon m,\qquad \frac{dp}{dt}=\phi\,m\,\psi\Bigl(\frac pC\Bigr)-(\pi+\omega)p ,$$

where $\phi$ is the oviposition rate at low density, $\psi$ is a continuously differentiable saturation function with $\psi'<0$ on $(0,1)$, $\psi([0,1])\subset[0,1]$, $\psi(0)=1$, $\psi(1)=0$, $\omega$ the maturation rate of immatures, $\pi$ their death rate, $\chi$ and $\zeta$ the fractions passing from larva to pupa and from pupa to adult, $\kappa$ the female fraction, and $\epsilon$ the adult death rate. The initial values are $m_0=m(0)$ and $p_0=p(0)$. The biological region is $\Omega=\{m\ge0,\ 0\le p\le C\}$.

**Theorem.** Solutions with $m_0,p_0\ge0$, $m_0+p_0>0$ stay strictly positive for $t>0$, and $\Omega$ is positively invariant (indeed $p<C$ for all $t>0$).

## Expansion

Positivity: multiplying the equations by $p$ and $m$ and adding gives $\frac{d(mp)}{dt}>-(\epsilon+\pi+\omega)mp$, so $mp$ stays positive; at a first time with $p=C$ one would have $\dot p=-(\pi+\omega)C<0$, a contradiction.

## Sources

- Emilene Pliego Pliego, Jorge Velázquez-Castro, Andrés Fraguela Collar, "Seasonality on the life cycle of Aedes aegypti mosquito and its statistical relation with dengue outbreaks", Applied Mathematical Modelling 50 (2017), 484–496, <https://doi.org/10.1016/j.apm.2017.06.003>. Published version of arXiv:1605.06430, cited next; locators there refer to the arXiv version.
- E. Pliego Pliego, J. Velázquez-Castro, A. Fraguela-Collar, "Seasonality on the life cycle of Aedes aegypti mosquito and its effects on dengue outbreaks", arXiv:1605.06430 (2016), Section 3 (Analysis of the model), Theorem 1. <https://doi.org/10.48550/arXiv.1605.06430>

# Kermack–McKendrick threshold theorem for endemicity with replenishment

With a constant supply of new susceptibles and age-of-infection-dependent infectivity, the Kermack–McKendrick renewal model has an endemic equilibrium with susceptible density equal to the reciprocal of the integrated infectivity kernel, which exists exactly when the supplied susceptible density exceeds that value.

Let susceptibles be replenished so that in the absence of infection their density tends to $S_0>0$, let an individual infected for time $\tau$ infect susceptibles at rate $A(\tau)S$ with $A\ge 0$ integrable and $\int_0^\infty A(\tau)\,d\tau\in(0,\infty)$, and let infection be followed by removal with lasting immunity, as in the renewal formulation of Kermack and McKendrick.

**Theorem (Kermack and McKendrick, 1932).** Under the hypotheses above, an endemic equilibrium with positive incidence exists if and only if $S_0\int_0^\infty A(\tau)\,d\tau>1$, and at any endemic equilibrium the susceptible density is

$$
S^*=\frac{1}{\int_0^\infty A(\tau)\,d\tau},
$$

the disease-free state being unstable when $S_0\int_0^\infty A>1$; the linearization at the endemic state shows damped oscillatory approach to equilibrium.

## Depends on

None.

## Proof depends on

- [Solution of the Kermack–McKendrick age-of-infection model](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution-2.md)
- [Final-size equation (Kermack–McKendrick 1927)](../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-of-infection renewal model with susceptible inflow.
2. Endemic equilibrium and its existence threshold.
3. Linearization, characteristic equation and damped oscillations.

## Sources

- [W. O. Kermack and A. G. McKendrick, *Contributions to the mathematical theory of epidemics. II. —The problem of endemicity*, Proceedings of the Royal Society A 138 (1932), 55-83](https://doi.org/10.1098/rspa.1932.0171)

# Busenberg–van den Driessche disease transmission in a population of varying size

For an SIRS model in an exponentially growing or decaying population with disease-related deaths and standard incidence, the infected and immune proportions converge to a disease-free or a unique endemic equilibrium according to a threshold, independently of whether the total population grows or declines.

Let $N=S+I+R$ with births at per-capita rate $b>0$ into $S$, natural death rate $d>0$, standard incidence $\lambda SI/N$, recovery $\gamma>0$, loss of immunity $\delta\ge 0$ and disease death $\alpha\ge 0$, and let $i=I/N$, $z=R/N$ be the proportions, which satisfy an autonomous planar system on $\{i,z\ge 0,\ i+z\le 1\}$.

**Theorem (Busenberg and van den Driessche, 1990).** Under the hypotheses above, with

$$
R_0=\frac{\lambda}{\gamma+\alpha+b},
$$

if $R_0\le 1$ then $(i,z)\to(0,0)$, and if $R_0>1$ there is a unique endemic equilibrium in the interior of the simplex that attracts every solution with $i(0)>0$; the proof excludes periodic orbits with a Dulac function and uses the Poincaré-Bendixson theorem, while $N(t)$ grows, decays or stabilizes according to the sign of $b-d-\alpha i^*$.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SIRS model with varying total population and its reduction to proportions.
2. Equilibria of the proportion system and the threshold $R_0$.
3. Dulac function, Poincaré-Bendixson argument and behaviour of the total population.

## Sources

- [S. Busenberg and P. van den Driessche, *Analysis of a disease transmission model in a population with varying size*, Journal of Mathematical Biology 28 (1990), 257-270](https://doi.org/10.1007/BF00178776)

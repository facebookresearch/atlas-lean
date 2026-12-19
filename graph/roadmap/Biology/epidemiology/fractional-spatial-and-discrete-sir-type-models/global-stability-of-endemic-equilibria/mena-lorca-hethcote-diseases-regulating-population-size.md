# Mena-Lorca–Hethcote infectious diseases as regulators of population size

An infectious disease with disease-induced death can regulate a host population that would otherwise grow exponentially: once the infected fraction settles at its endemic level, the total population declines to zero, stabilizes or grows according to whether disease mortality exceeds the intrinsic growth rate.

Let a population of size $N(t)$ have per-capita birth rate $b>0$ and natural death rate $d>0$, with $r=b-d$, and let an SIR disease with standard incidence $\beta SI/N$, recovery $\gamma>0$ and disease-induced death $\alpha>0$ divide it into fractions $s,i,z$, newborns being susceptible. The fractions then obey an autonomous system independent of $N$, and

**Theorem (Mena-Lorca and Hethcote, 1992).** Under the hypotheses above, $\dot N=(r-\alpha i)N$; if $R_0=\beta/(\gamma+\alpha+b)\le 1$ then $i(t)\to 0$, and if $R_0>1$ then $i(t)\to i^*>0$, the endemic fraction, for every solution with $i(0)>0$, so that

$$
\lim_{t\to\infty}\frac{1}{t}\ln N(t)=r-\alpha i^*,
$$

hence $N(t)\to 0$ if $\alpha i^*>r$, $N(t)$ stays bounded away from $0$ and $\infty$ only in the nongeneric case $\alpha i^*=r$, and $N(t)\to\infty$ if $\alpha i^*<r$; for SIRS variants the endemic proportions can instead oscillate through a Hopf bifurcation.

## Depends on

None.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. SIR model with exponential demography and disease mortality; reduction to proportions.
2. Threshold $R_0$ and global convergence of the proportions via Dulac and Poincaré-Bendixson arguments.
3. Growth rate of the total population at the endemic proportions and the regulation thresholds.

## Sources

- [J. Mena-Lorca and H. W. Hethcote, *Dynamic models of infectious diseases as regulators of population sizes*, Journal of Mathematical Biology 30 (1992), 693-716](https://doi.org/10.1007/BF00173264)

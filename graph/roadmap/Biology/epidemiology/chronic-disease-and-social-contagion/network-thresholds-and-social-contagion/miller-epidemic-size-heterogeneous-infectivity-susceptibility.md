# Miller's epidemic size and probability with heterogeneous infectivity and susceptibility

In a large randomly mixing population, heterogeneity in infectivity changes only the probability of an epidemic and heterogeneity in susceptibility changes only its final size; each kind of heterogeneity can only decrease the quantity it affects.

Let individuals carry independent traits: infectivity $X\ge 0$ with $\mathbb{E}X=R_0>1$ and susceptibility $Y\ge 0$ with $\mathbb{E}Y=1$, i.i.d. across individuals with $X$ independent of $Y$. In a population of size $N\to\infty$, an infective with infectivity $x$ infects each individual of susceptibility $y$ independently with probability $1-e^{-xy/N}$. Let $P$ be the limiting probability that one initial infective causes a major outbreak and $A$ the limiting final fraction infected in a major outbreak.

**Theorem (Miller, 2007).** Under the hypotheses above, $P$ is the largest solution in $[0,1]$ of the first equation and $A$ the largest solution in $[0,1]$ of the second:

$$
1-P=\mathbb{E}\bigl[e^{-XP}\bigr],\qquad 1-A=\mathbb{E}\bigl[e^{-YR_0A}\bigr],
$$

so $P$ depends only on the law of $X$ and $A$ only on the law of $Y$; by Jensen's inequality both are at most the homogeneous value $\tau$ solving $1-\tau=e^{-R_0\tau}$, with $P<\tau$ unless $X$ is constant and $A<\tau$ unless $Y$ is constant.

## Depends on

None.

## Proof depends on

- [Extinction probability of a Galton–Watson process](../../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
- [Jensen's inequality](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Branching approximation of the early epidemic in which offspring numbers are mixed Poisson with mean $X$.
2. Final-size equation in which escape probability depends on susceptibility and the mean infectivity of infected individuals.
3. Comparison with the homogeneous case by Jensen's inequality.

## Sources

- [J. C. Miller, *Epidemic size and probability in populations with heterogeneous infectivity and susceptibility*, Physical Review E 76 (2007), 010101](https://doi.org/10.1103/PhysRevE.76.010101)

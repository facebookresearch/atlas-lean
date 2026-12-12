# Weissman–Barton limit to the rate of adaptive substitution in sexual populations

Sweeps of beneficial mutations interfere with one another in sexual genomes. In an additive approximation, Weissman and Barton found that the rate of adaptive substitution per unit map length approaches a limit independent of selection strength and population size as mutation density grows, while simulations show the full model slowly exceeding it.

Let a sexual population of size $N$ have a genome of map length $R$ Morgans along which beneficial mutations of advantage $s > 0$ arise uniformly with density $U_b$ per Morgan per generation, $Ns \gg 1$. In the authors' additive approximation (their Eqs. 6–8) the reductions in a new mutation's establishment probability caused by sweeps at linked sites are added over sweeps, and trajectories of mutations at intermediate frequency are assumed unaffected by interference.

**Theorem (Weissman and Barton, 2012).** Under the hypotheses above, in the additive approximation the substitution rate $\Lambda$ per Morgan per generation is determined by the authors' Eq. (8), and as $U_b \to \infty$ in the regime in which interference is dominated by tightly linked sweeps it tends to a limit that does not depend on $s$ or $N$:

$$
\lim_{U_b \to \infty}\Lambda(U_b) = \Lambda_\infty,
$$

with $\Lambda_\infty$ given by the authors. Outside that regime, for example for short map lengths, loosely linked sweeps also contribute, as discussed after their Eq. (8). In simulations of the full model the rate exceeds $\Lambda_\infty$ at high mutation density and continues to grow slowly, so the limit belongs to the approximation.

## Depends on

- [Haldane's survival probability of a mutant](../../haldane-s-survival-probability-of-a-beneficial-m/survival-prob.md)
- [Logistic trajectory of a selective sweep](../../../detecting-selection/selective-sweeps/sweep-traj.md)

## Proof depends on

- [Haldane's survival probability of a mutant](../../haldane-s-survival-probability-of-a-beneficial-m/survival-prob.md)
- [Logistic trajectory of a selective sweep](../../../detecting-selection/selective-sweeps/sweep-traj.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Establishment probability and logistic sweep trajectories.
2. Additive approximation for the effect of linked sweeps on establishment.
3. Self-consistent rate, its limit independent of $s$ and $N$, and comparison with simulations.

## Sources

- [D. B. Weissman and N. H. Barton, *Limits to the rate of adaptive substitution in sexual populations*, PLoS Genet. 8 (2012), e1002740](https://doi.org/10.1371/journal.pgen.1002740)

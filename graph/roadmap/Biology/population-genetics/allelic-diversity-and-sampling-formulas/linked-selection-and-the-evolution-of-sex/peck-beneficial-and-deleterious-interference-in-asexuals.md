# Peck's ruby-in-the-rubbish theorem on beneficial–deleterious interference

In an asexual population a new beneficial mutation is usually born on a background carrying deleterious mutations. Peck modelled its establishment as survival of a multitype branching process; it survives with positive probability exactly when its within-class growth factor exceeds one, and two single-type processes bound its survival probability.

Let a large asexual population be at the Poisson mutation–selection equilibrium for deleterious mutations with genomic rate $U > 0$ and multiplicative effect $s_d \in (0,1)$, so mean fitness is $e^{-U}$. Let a beneficial mutation of effect $s_b > 0$ arise on a background with $k$ mutations; each descendant in class $j \ge k$ has a Poisson number of offspring with mean $m_j = (1+s_b)(1-s_d)^je^{U}$, and each offspring independently stays in class $j$ with probability $e^{-U}$ and otherwise moves to a higher class. Let $\pi_k$ be the probability that the lineage survives forever, and $\pi(\lambda)$ the survival probability of a Galton–Watson process with Poisson($\lambda$) offspring.

**Theorem (Peck, 1994).** Under the hypotheses above, the within-class offspring of a class-$j$ individual are Poisson with mean $(1+s_b)(1-s_d)^j$ by Poisson thinning, and every descendant has total offspring mean at most $m_k$; hence

$$
\pi\big((1+s_b)(1-s_d)^k\big) \le \pi_k \le \pi\big((1+s_b)(1-s_d)^ke^{U}\big),
$$

and $\pi_k > 0$ if and only if $(1+s_b)(1-s_d)^k > 1$. Positivity follows from the lower bound. For the converse, the within-class means $(1+s_b)(1-s_d)^j$ are at most one for all $j \ge k$, and the total means $m_j \to 0$, so there is $J$ with $m_j \le 1/2$ for $j \ge J$. The within-class process of class $k$ is a critical or subcritical Poisson Galton–Watson process, so it dies out and sends finitely many emigrants upward almost surely; repeating this for classes $k+1, \dots, J-1$ in turn leaves finitely many individuals reaching classes at least $J$, each founding a subcritical process that dies out. The lower bound is the within-class process alone; descendants in higher classes can raise $\pi_k$ above it.

## Depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)

## Proof depends on

- [Poisson equilibrium of multiplicative mutation–selection balance in an asexual population](../../mutation-selection-balance/poisson-equilibrium-of-asexual-mutation-selection-balance.md)
- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)
- [Binomial thinning of a Poisson law](../../../../Probability/distributions/discrete/binomial-thinning-poisson-measure.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Poisson background distribution and the multitype branching process of the beneficial lineage.
2. Thinning and domination arguments giving the two single-type bounds.
3. Extinction through finitely many critical or subcritical classes and a uniformly subcritical tail.

## Sources

- [J. R. Peck, *A ruby in the rubbish: beneficial mutations, deleterious mutations and the evolution of sex*, Genetics 137 (1994), 597–606](https://doi.org/10.1093/genetics/137.2.597)

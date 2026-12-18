# O'Connell's limit theorem for the genealogy and age of the most recent common ancestor in branching processes

For a critical Galton-Watson process conditioned to survive to generation $n$, the generation of the most recent common ancestor of the population, divided by $n$, converges to a uniform law.

Let $(Z_k)$ be a Galton-Watson process with $Z_0 = 1$ and offspring law of mean $1$ and finite positive variance $\sigma^2$. For $n \ge 1$, on the event $\{Z_n \gt 0\}$, let $M_n$ be the generation of the most recent common ancestor of the $Z_n$ individuals of generation $n$, so that $n - M_n$ is its age.

**Theorem (Zubkov, 1975; O'Connell, 1995).** Conditionally on $\{Z_n \gt 0\}$, as $n \to \infty$,

$$
\frac{M_n}{n} \xrightarrow{\ d\ } U, \qquad U \sim \mathrm{Uniform}[0,1].
$$

O'Connell describes the whole reduced genealogical tree of generation $n$, rescaled by $n$, through a limiting point process of coalescence times, and shows that for supercritical processes the most recent common ancestor stays at a tight distance from the root, in contrast with coalescent-based dating.

## Depends on

- [Genealogy](../../../../Probability/branching-processes/galton-watson-process/genealogy.md)

## Proof depends on

- [The genealogy of one ancestor's family in a linear-fractional Galton–Watson tree](../../ancestral-lineage-counting-and-tavar-s-formula/genealogy-linear-fractional.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Galton-Watson processes conditioned on survival and the reduced tree of ancestors of generation $n$.
2. Kolmogorov's and Yaglom's asymptotics for survival probabilities and their use to compute the law of $M_n$.
3. Convergence of the rescaled reduced tree and the uniform limit, with the supercritical comparison.

## Sources

- [O'Connell, *The genealogy of branching processes and the age of our most recent common ancestor*, Advances in Applied Probability (1995)](https://doi.org/10.2307/1427834)

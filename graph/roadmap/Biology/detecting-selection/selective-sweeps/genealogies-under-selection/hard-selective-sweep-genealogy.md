# Genealogies under a hard selective sweep

Let a favored allele $B$ at a selected locus sweep through a population of $2N$ chromosomes, with $M(t)$ copies of $B$ at time $t$, and let a neutral locus be at recombination probability $r$ per generation from it. Durrett and Schweinsberg (2004), restating Kaplan, Hudson and Langley (1989), trace $k$ copies of the neutral locus back through the sweep as a coalescent in a population subdivided into the $B$ and $b$ backgrounds: with $i$ lineages in $B$ and $j$ in $b$, the transitions are $(i, j) \to (i - 1, j + 1)$ at rate $ir(2N - M(t) - j)/(2N)$, $(i, j) \to (i - 1, j)$ at rate $i[(1 - r)(i - 1)/M(t) + r(i + j - 1)/(2N)]$, $(i, j) \to (i + 1, j - 1)$ at rate $jr(M(t) - i)/(2N)$, and $(i, j) \to (i, j - 1)$ at rate $j[(1 - r)(j - 1)/(2N - M(t)) + r(i + j - 1)/(2N)]$; unlike Kaplan, Hudson and Langley, these rates keep the event that recombination and coalescence occur in one step. In the logistic sweep model, the fraction $p(t) = M(t)/2N$ follows $dp/dt = sp(1 - p)$ from $p(0) = 1/(2N)$ to $p(\tau) = 1 - 1/(2N)$, so $\tau = (2/s)\log(2N - 1)$. Kaplan, Hudson and Langley's relation $H_\infty/H_0 = p_{22}$, with $p_{22}$ the probability that two lineages sampled in $B$ at the end of the sweep have distinct ancestors at its start, gives the reduction in heterozygosity at the neutral locus. Its strong-selection limit, as $N \to \infty$ with $r\log(2N)/s$ converging and $s(\log N)^2 \to \infty$ (Proposition 2), is the joint escape law of the sampled lineages.

## Depends on

- [Logistic trajectory of a selective sweep](../sweep-traj.md)
- [Duration of a complete deterministic sweep](../sweep-duration-full.md)
- [Joint escape of sampled lineages from a selective sweep](escape-from-a-sweep-by-recombination.md)
- [Three-phase approximation to the path of a hard sweep](three-phase-sweep-path.md)

## Proof depends on

- [Sweep trajectory solves the logistic equation](../has-deriv-at-sweep-traj.md)
- [Sweep trajectory reaches its target at the sweep duration](../sweep-traj-sweep-duration.md)
- [Neutral heterozygosity retained after a hard sweep](heterozygosity-and-distinct-sweep-ancestors.md)
- [Multiple merger in the limit of a single hard sweep](single-sweep-merger-limit.md)

## Expansion

1. The two-background coalescent with the four transition rates for a given path $M(t)$, including simultaneous recombination and coalescence.

## Sources

- R. Durrett and J. Schweinsberg, Approximating selective sweeps, Theor. Popul. Biol. 66 (2004), 129–138, Introduction, equations (2)–(3), Propositions 1–2. <https://doi.org/10.1016/j.tpb.2004.04.002>
- Original result: N. L. Kaplan, R. R. Hudson and C. H. Langley, The "hitchhiking effect" revisited, Genetics 123 (1989), 887–899. <https://doi.org/10.1093/genetics/123.4.887> The two-background coalescent and the heterozygosity relation follow Durrett and Schweinsberg (2004).
- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), 2nd ed., Springer (2008), author's final version, §6.1.3, pp. 197–199 (three phases), §6.5, pp. 228–231 (logistic path), p. 233, equation (6.42) and Theorem 6.17 (heterozygosity and ancestor counts), and §6.6, p. 235 (single merger).

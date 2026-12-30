# Three-phase approximation to the path of a hard sweep

Let $N$ and $m$ be integers with $1<m<N$. Consider a sweep from one copy of $B$ to fixation in a population of $2N$ chromosomes. In Durrett's Moran model the fitnesses of $B$ and the original allele $b$ are $1$ and $1-s$, respectively, with $0<s\leq 1$. Use $m$ copies, or frequency $\varepsilon=m/(2N)$, as the cutoff for a rare allele. Durrett takes $m$ on the scale of $2N/\log N$.

The three-phase approximation to fixation uses the following models in forward time:

1. **Rare $B$.** Start the $B$ count at one. Use a supercritical branching process with birth rate $1$ and death rate $1-s$ per copy. The first phase of a successful sweep ends when this count first reaches $m$; paths that die out first do not give a sweep.
2. **Both alleles common.** Follow the deterministic [logistic trajectory](../sweep-traj.md) for the frequency $x$ of $B$, with $x'=sx(1-x)$, from $\varepsilon$ to $1-\varepsilon$.
3. **Rare $b$.** Start the count of $b$ at $m$. Use a subcritical branching process with birth rate $1-s$ and death rate $1$ per copy, stopping when the last copy of $b$ disappears.

Both branching processes are in continuous time. The rates in the first phase describe the process before conditioning on success.

## Depends on

- [Linear birth–death transition rates, with killing rate zero](../../../../Probability/branching-processes/linear-birth-death-process/is-forward-solution-2.md)
- [Logistic trajectory of a selective sweep](../sweep-traj.md)

## Sources

- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), 2nd ed., Springer (2008), author's final version, §6.1, pp. 191–192 (fitness convention), §6.1.3, pp. 197–199 (the three phases used by Kaplan, Hudson and Langley), and §6.5, p. 228 (application to hitchhiking).

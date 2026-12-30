# Detailed balance at pairwise SMC′ candidate recombinations

Consider two sequences at constant population size in units of time in which a pair of lineages coalesces at rate $1$. Let $K'(t,B)$ be the probability that the next candidate recombination in SMC′ takes the tree from height $t>0$ to a height in the Borel set $B\subseteq(0,\infty)$. This chain counts every candidate, even when the height stays the same.

The probability law $\mu(dt)=t e^{-t}\,dt$ on $(0,\infty)$ is reversible for $K'$. Explicitly, for all Borel sets $A,B\subseteq(0,\infty)$,

$$
\int_A K'(t,B)\,\mu(dt)=\int_B K'(v,A)\,\mu(dv).
$$

In particular, $\mu$ is invariant: $\int_0^\infty K'(t,B)\,\mu(dt)=\mu(B)$ for every such $B$.

## Depends on

- [Pairwise SMC′ height kernel at a candidate recombination](pairwise-smc-prime-candidate-kernel.md)

## Proof depends on

- [Atom and density of the pairwise SMC′ candidate kernel](pairwise-smc-prime-atom-and-density.md)

## Sources

- S. Carmi, P. R. Wilton, J. Wakeley and I. Pe’er, [A Renewal Theory Approach to IBD Sharing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4179929/), *Theoretical Population Biology* 97 (2014), 35–48, author manuscript PMC4179929.1, §2.1 and §2.4, equation (6) and the paragraph immediately following it (stationary density and detailed balance).

# Invariant law at visible height changes in pairwise SMC′

Take two sequences at constant population size and use time units in which a pair of lineages coalesces at rate $1$. Write $K'(t,\cdot)$ for the SMC′ height law after one candidate recombination from height $t>0$, and $a(t)=K'(t,\{t\})$ for the probability of no change.

The visible-change chain records heights only when they change. Its transition kernel is the conditional law given a change: for every Borel set $B\subseteq(0,\infty)$,

$$
Q(t,B)=\frac{K'(t,B\setminus\{t\})}{1-a(t)},
\qquad 1-a(t)=\frac{2t+1-e^{-2t}}{4t}>0.
$$

An invariant probability law for $Q$ has Lebesgue density

$$
p(t)=\frac{t e^{-t}(1-a(t))}{2/3}
=\frac{3}{8}e^{-t}(2t+1-e^{-2t}),\qquad t>0.
$$

That is, $\int_0^\infty Q(t,B)p(t)\,dt=\int_B p(v)\,dv$ for every such $B$. This describes the chain in stationarity, not an initial law for the first change after an arbitrary sequence coordinate.

## Depends on

- [Pairwise SMC′ height kernel at a candidate recombination](pairwise-smc-prime-candidate-kernel.md)

## Proof depends on

- [Atom and density of the pairwise SMC′ candidate kernel](pairwise-smc-prime-atom-and-density.md)
- [Detailed balance at pairwise SMC′ candidate recombinations](pairwise-smc-prime-detailed-balance.md)

## Sources

- S. Carmi, P. R. Wilton, J. Wakeley and I. Pe’er, [A Renewal Theory Approach to IBD Sharing](https://pmc.ncbi.nlm.nih.gov/articles/PMC4179929/), *Theoretical Population Biology* 97 (2014), 35–48, author manuscript PMC4179929.1, §2.1, §2.4, equations (6), (8)–(9) and Table 3, steps 5–11, and §3.2, equation (19) for the normalizing constant.

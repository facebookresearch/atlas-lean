# Marginal distribution of the inheritance vector

This page concerns the inheritance distribution. It models which of the two parental haplotypes each of $N$ linked loci of a gamete is copied from. It answers one question: how likely is a single locus to be copied from the first or from the second haplotype, in terms of the recombination frequencies?

**Inheritance distribution.** A random vector $J\in\{0,1\}^N$ follows $\mathcal I(r,\alpha_0)$, with recombination frequencies $r\in[0,0.5]^{N-1}$ between consecutive loci, if $\Pr(J_1=0)=\alpha_0$ and, for $i\ge2$, conditionally on the earlier loci,

$$\Pr(J_i=J_{i-1}\mid J_1,\dots,J_{i-1})=1-r_{i-1},\qquad \Pr(J_i=1-J_{i-1}\mid J_1,\dots,J_{i-1})=r_{i-1}.$$

So the probability of a switch between loci $i-1$ and $i$ is $r_{i-1}$, whatever the states of the earlier loci. Here $J_i=0$ means locus $i$ of the gamete is copied from the first haplotype and $J_i=1$ from the second.

**Proposition.** Define $\phi_1(r)=0$, $\phi_2(r)=r_1$ and $\phi_i(r)=r_{i-1}+(1-2r_{i-1})\phi_{i-1}(r)$ for $i\ge3$. If $J\sim\mathcal I(r,\alpha_0)$ then, for every locus $i\in\{1,\dots,N\}$,

$$\Pr(J_i=0)=\alpha_0+(1-2\alpha_0)\phi_i(r),\qquad \Pr(J_i=1)=1-\alpha_0+(2\alpha_0-1)\phi_i(r).$$

## Expansion

$J$ is a two-state Markov chain whose state flips between loci $i-1$ and $i$ with probability $r_{i-1}$. So $\phi_i$ is the probability of an odd number of flips between locus $1$ and locus $i$. The recursion conditions on the last step, and the marginals follow from the initial distribution.

## Sources

- Ahadi P, Balasundaram B, Borrero JS, Chen C, "Development and optimization of expected cross value for mate selection problems" (2024), Proposition 1, <https://doi.org/10.1038/s41437-024-00697-y>, PMCID PMC11286873.

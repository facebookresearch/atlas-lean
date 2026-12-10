# DCJ distance estimator from breakpoints

This page concerns estimating, by the method of moments, the number of DCJ operations that separate two genomes in the mechanistic DCJ model. The estimate uses only the number of breakpoints observed between the two genomes.

Model a genome on $2g$ gene extremities as a matching of **adjacencies**: $a$ observed adjacencies between consecutive genes, completed to a perfect matching of $n$ adjacencies by adding telomeric and $f$ fictional elements (with $f$ and the number of telomeres $o(n)$). A **double cut-and-join (DCJ)** replaces two distinct adjacencies $AB, CD$ by $AC, BD$ or by $AD, BC$. In the **mechanistic DCJ model**, each step picks one of the $n(n-1)$ equiprobable DCJs on the completed genome. A **breakpoint** of $G$ with respect to $G'$ is an observed adjacency $AB$ of $G$ such that $A$ and $B$ are not adjacent in $G'$. Let $G_1$ and $G_2$ be two genomes on the same genes. Let $B$ be the observed number of breakpoints of $G_1$ with respect to $G_2$, let $a$ be the number of observed adjacencies of $G_1$, and let $n$ be the total number of adjacencies, with the parameter $f$ common to $G_1$ and $G_2$.

**Definition.** Let $\mathbb E[B_k] = a\,\frac{2n - 2}{2n - 1}\left[1 - \left(1 - \frac{1}{n-1} - \frac1n\right)^{k}\right]$ be the expected number of breakpoints after $k$ random DCJs. Inverting it gives the distance estimator

$$\widetilde{\mathrm{DCJ}}(G_1, G_2) = \frac{\log\!\Big(1 - \dfrac{B\,(2n-1)}{a\,(2n-2)}\Big)}{\log\!\Big(1 - \dfrac{1}{n-1} - \dfrac1n\Big)}$$

from the observed number $B$ of breakpoints.

## Depends on

- [Exact expected number of breakpoints under DCJ](exact-expected-number-of-breakpoints-under-dcj.md)

## Proof depends on

- [Exact expected number of breakpoints under DCJ](exact-expected-number-of-breakpoints-under-dcj.md)

## Sources

- P. Biller, L. Guéguen, E. Tannier, "Moments of genome evolution by Double Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, the distance estimator in section "Closed formula for the expected number of breakpoints" (after the proof of Theorem 1), <https://doi.org/10.1186/1471-2105-16-S14-S7>, PMCID PMC4602343.

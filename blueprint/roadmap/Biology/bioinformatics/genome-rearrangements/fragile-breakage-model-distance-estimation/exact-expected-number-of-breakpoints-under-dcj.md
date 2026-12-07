# Exact expected number of breakpoints under DCJ

This page concerns the mechanistic double cut-and-join (DCJ) model of genome rearrangement. It asks how many breakpoints a genome is expected to have with respect to the genome obtained from it by a fixed number $k$ of random DCJ operations.

Model a genome on $2g$ gene extremities, where $g$ is the number of genes, as a matching of **adjacencies**: $a$ observed adjacencies between consecutive genes, completed to a perfect matching of $n$ adjacencies by adding telomeric and $f$ fictional elements (with $f$ and the number of telomeres $o(n)$). So $n = 2g - a + f/2$ is the total number of observed, telomeric and fictional adjacencies. A **double cut-and-join (DCJ)** replaces two distinct adjacencies $AB, CD$ by $AC, BD$ or by $AD, BC$. In the **mechanistic DCJ model**, each step picks one of the $n(n-1)$ equiprobable DCJs on the completed genome, so genomes evolve as a Markov chain on perfect matchings. A **breakpoint** of $G$ with respect to $G'$ is an observed adjacency $AB$ of $G$ such that $A$ and $B$ are not adjacent in $G'$. Write $B_k$ for the number of breakpoints of $G$ with respect to $G_k$.

**Theorem.** If $G_k$ is obtained from $G$ by $k$ random DCJs, the expected number of breakpoints is

$$\mathbb E[B_k] = a\,\frac{2n - 2}{2n - 1}\left[1 - \left(1 - \frac{1}{n-1} - \frac1n\right)^{k}\right],$$

where $a$ is the number of observed adjacencies and $n$ is the total number of adjacencies.

## Depends on

- [Double-cut-and-join distance formula](../double-cut-and-join-distance/dcj-distance.md)

## Proof depends on

None.

## Expansion

Let $P_k$ be the probability that a given adjacency of $G$ is absent in $G_k$; by symmetry it does not depend on the adjacency, so $\mathbb E[B_k] = aP_k$. One DCJ cuts a present adjacency with probability $p_s = 2(n-1)/(n(n-1)) = 2/n$ and recreates an absent one with probability $1/(n(n-1))$, so $P_k = P_{k-1}(q_u - p_s) + p_s$ with $q_u = 1 - \frac{1}{n(n-1)}$ and $P_0 = 0$. Solving this linear recurrence gives $P_k = \frac{p_s}{1 - q_u + p_s}\big(1 - (q_u - p_s)^k\big)$, and $q_u - p_s = 1 - \frac{1}{n-1} - \frac1n$.

## Sources

- P. Biller, L. Guéguen, E. Tannier, "Moments of genome evolution by Double Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, Theorem 1 (Eq. 1), section "Closed formula for the expected number of breakpoints", <https://doi.org/10.1186/1471-2105-16-S14-S7>, PMCID PMC4602343.

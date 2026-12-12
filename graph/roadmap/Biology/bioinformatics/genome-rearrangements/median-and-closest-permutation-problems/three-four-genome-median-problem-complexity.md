# Computational complexity of the (3,4)-genome median problem

For three circular genomes and the $\sigma_4$ distance, the first distance strictly between the breakpoint and the double-cut-and-join (DCJ) distances, Cunha, Nascimento, Braga and Stoye leave open whether there exists a polynomial-time algorithm for the genome median problem or whether it is NP-hard.

**Genomes and distances.** A circular genome on a set $\mathcal G$ of $n$ genes is a perfect matching (its adjacencies) on the $2n$ gene extremities $\{g^t,g^h: g\in\mathcal G\}$. The breakpoint graph of two such genomes is the union of the two matchings, as in [the circular breakpoint graph](../cost-constrained-double-cut-and-join-scenarios/breakpoint-graph.md); it decomposes into alternating cycles, and $c_i$ is the number of cycles of length $i$ ($i$ even). For an even integer $k\ge 2$ let $\sigma_k=c_2+c_4+\cdots+c_k$ and

$$d_k(G_1,G_2)=n-\sigma_k ,$$

so that $d_2$ is the breakpoint distance and $d_\infty$ the [DCJ distance](../cost-constrained-double-cut-and-join-scenarios/dcj-dist.md).

**$(\ell,k)$-Median.** Given $\ell\ge 3$ circular genomes $G_1,\dots,G_\ell$ on $\mathcal G$, an even $k\ge 2$ and a bound, decide whether some circular genome $M$ on $\mathcal G$ has $\sum_{i=1}^\ell d_k(G_i,M)$ at most the bound.

**Question.** Is $(3,4)$-Median solvable in polynomial time, or is it NP-hard?

## What would settle it

A polynomial-time algorithm computing a median of three circular genomes under $d_4$, or a polynomial-time reduction from an NP-complete problem to $(3,4)$-Median.

## Status

Status (as of 2026-12-12): Open problem as posed by Cunha, Nascimento, Braga and Stoye (2026, abstract and Table 1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source writes: "A central open problem in this setting is the $(3,4)$-Median problem, which asks for a median of three genomes under the $\sigma_4$ distance, the first intermediate distance after the breakpoint distance." It proves $(\ell,6)$-Median NP-complete for every $\ell\ge 4$ and $(3,12)$-Median NP-complete, extends hardness to all larger even $k$ in these two regimes, and its Table 1 lists the remaining open cases, including $(\ell,4)$ for every $\ell\ge 3$. For circular genomes the median problem is polynomial under the breakpoint distance and NP-hard under the DCJ distance (Tannier, Zheng and Sankoff).

## Depends on

- [Circular breakpoint graph of two genomes](../cost-constrained-double-cut-and-join-scenarios/breakpoint-graph.md)
- [DCJ distance on the circular breakpoint graph](../cost-constrained-double-cut-and-join-scenarios/dcj-dist.md)

## Proof depends on

None.

## Expansion

A formal statement defines circular genomes as perfect matchings on gene extremities, the breakpoint graph of two genomes and its alternating-cycle counts $c_i$, the distances $d_k$, and the decision problem $(\ell,k)$-Median. The question is the disjunction between membership of $(3,4)$-Median in P and its NP-hardness.

## Sources

- L. Cunha, T. L. Nascimento, M. D. V. Braga, J. Stoye, "On the complexity of the $(\ell,k)$-median problems", in *Workshop on Algorithms in Bioinformatics (WABI 2026)*, Leibniz International Proceedings in Informatics 390 (2026), 19. <https://doi.org/10.4230/LIPIcs.WABI.2026.19>
- E. Tannier, C. Zheng, D. Sankoff, "Multichromosomal median and halving problems under different genomic distances", *BMC Bioinformatics* 10 (2009), 120. <https://doi.org/10.1186/1471-2105-10-120>

# Wright–Fisher sampling after migration among finitely many demes

Consider a neutral locus with two alleles and no mutation in $d \ge 1$ demes. In each generation deme $i$ has $M_i$ gene copies, where $M_1,\ldots,M_d$ are fixed positive integers. Write $x_i$ for the frequency of allele $A$ in deme $i$, so $M_i x_i \in \{0,\ldots,M_i\}$.

Let $P=(p_{ij})_{i,j=1}^d$ be a backward migration matrix: $p_{ij}\ge 0$, $\sum_{j=1}^d p_{ij}=1$, and $p_{ij}$ is the probability that a new copy in deme $i$ has its parent in deme $j$. The frequency of $A$ in the pool from which deme $i$ draws is

$$y_i=\sum_{j=1}^d p_{ij}x_j.$$

Let $Y_i$ count the copies of $A$ in deme $i$ in the next generation. The **migration-first Wright–Fisher transition** from $x=(x_1,\ldots,x_d)$ is the law of the new frequencies $x'=(Y_1/M_1,\ldots,Y_d/M_d)$. Conditional on $x$, the counts are independent with

$$Y_i\sim\operatorname{Binomial}(M_i,y_i),\qquad 1\le i\le d.$$

Here each of the $M_i$ draws chooses its parental deme with probabilities given by row $i$ of $P$ and samples a gene copy uniformly with replacement from that deme.

## Depends on

- [One generation of the neutral Wright–Fisher chain](../../diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-step.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), [author’s final version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), §4.5, pp. 146–148, especially the frequency update above Figure 4.6 and the sampling rule before (4.9); §1.2, pp. 5–6, (1.1), for the binomial sampling convention.
- O. Hössjer, L. Laikre and N. Ryman, “Assessment of the Global Variance Effective Size of Subdivided Populations, and Its Relation to Other Effective Sizes”, *Acta Biotheoretica* 71 (2023), article 19, §2, pp. 5, 7–8, steps 1–3 of the MF/FF model, for pool mixing and independent sampling across demes in the diploid case with irreducible $P$ and local effective sizes equal to census sizes. [NLM, PMC10352448, version 1](https://doi.org/10.1007/s10441-023-09470-w).

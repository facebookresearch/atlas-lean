# Theoretical guarantees for pedigree reconstruction from extant genomes

Open problem: determine whether there exist guarantees for reconstructing a pedigree from the genomes of its extant generation, in the random monogamous pedigree model of Kim, Mossel, Ramnarayan and Turner, when the mean number of children per couple is close to $2$, when the alphabet of founder symbols is finite, or when blocks are not inherited independently from the parents.

**Model.** Fix a founding generation of size $N_T$, a number of generations $T\ge1$ and a mean number of children $\alpha>0$. In each generation the individuals mate monogamously at random, and each couple has a number of children distributed as $\mathrm{Poisson}(\alpha)$, independently of the other couples; this is repeated for $T$ generations, and the last generation is extant. Every individual carries a sequence of $B$ blocks. Each founder's blocks are independent uniform draws from an alphabet $\Sigma$, and in each block a child inherits, with probability $1/2$ each, its mother's or its father's symbol, independently across blocks and children. A reconstruction algorithm sees only the block sequences of the extant individuals and outputs a pedigree.

**Question.** Determine which reconstruction guarantees (the fraction of each generation recovered up to isomorphism, the success probability, the sequence length $B$ as a function of $N_T$, and the running time) can be established in this model (i) when $\alpha$ is very close to $2$, (ii) when the alphabet $\Sigma$ is finite, and (iii) for models of inheritance in which blocks are not inherited independently from the parents.

## What would settle it

- For each of (i), (ii) and (iii), a theorem giving an algorithm and explicit conditions on $(\alpha,|\Sigma|,B,T,N_T)$ under which it reconstructs a stated fraction of every generation with a stated probability, together with a matching impossibility result showing which guarantees fail outside those conditions.

## Status

Status (as of 2026-12-12): Open problem as posed by Kim, Mossel, Ramnarayan and Turner (2020, §1, Question 1 of arXiv:2005.03810v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Question 1 of the source reads: "What theoretical guarantees can be established for pedigree reconstruction in the context of our generative model when α is very close to 2? What about when the size of the alphabet Σ is finite? Can we analyze more generic models of inheritance where blocks are not inherited i.i.d. from parents?" The source is an unrefereed preprint. Steel and Hein (2006) and Thatte and Steel (2008) study pedigree reconstruction from combinatorial and stochastic perspectives.

## Remarks

The source's claims beyond the statement above. "Let α and β denote sufficiently large absolute constants independent of $N_T$, the size of the founding population. Let ε denote a sufficiently small absolute constant independent of $N_T$. Assume that the alphabet size |Σ| is very large with respect to $N_T$. Then given extant genetic data produced from the generative model with alphabet Σ, growth rate α, gene sequence length B = β log $N_T$, and number of generations T = ε log $N_T$ as described above, the algorithm Rec-Gen recovers 90% of the true pedigree in every generation, with high probability." (Kim, Mossel, Ramnarayan and Turner, arXiv:2005.03810v1, §1, Theorem 1.1, informal version of Theorem 6.1.) The source is an unrefereed preprint.

## Depends on

None.

## Proof depends on

None.

## Expansion

A complete expansion gives each of the three parts its own pages: for (i), the regime $\alpha=2+\eta$ with $\eta\downarrow0$, with pages for achievability and for impossibility; for (ii), a fixed finite $|\Sigma|$, with pages for achievability and impossibility as functions of $B$ and $T$; for (iii), a stated family of correlated block-inheritance models. Each page states a precise success event, defined as recovery of a stated fraction of each generation up to an isomorphism fixing the extant individuals, and explicit parameter conditions.

## Sources

- Mike Steel and Jotun Hein, "Reconstructing pedigrees: a combinatorial perspective", *Journal of Theoretical Biology* 240 (2006), 360–367. <https://doi.org/10.1016/j.jtbi.2005.09.026>
- Bhalchandra D. Thatte and Mike Steel, "Reconstructing pedigrees: a stochastic perspective", *Journal of Theoretical Biology* 251 (2008), 440–449. <https://doi.org/10.1016/j.jtbi.2007.12.004>
- Younhun Kim, Elchanan Mossel, Govind Ramnarayan and Paxton Turner, "Efficient reconstruction of stochastic pedigrees", arXiv:2005.03810v1 (2020), §1, Theorem 1.1 and Question 1 (unrefereed preprint). <https://arxiv.org/abs/2005.03810v1>

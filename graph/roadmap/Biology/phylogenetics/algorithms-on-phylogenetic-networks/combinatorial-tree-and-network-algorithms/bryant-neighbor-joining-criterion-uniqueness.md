# Bryant's uniqueness of the neighbor-joining selection criterion

Among agglomerative selection criteria that are linear in the dissimilarities, symmetric under relabelling and always select a cherry on tree metrics, the neighbor-joining Q-criterion is the only one up to positive scaling and terms independent of the pair.

Let $n\ge4$ and consider criteria $Q_d(i,j)=\sum_{k<l}c_{ij,kl}\,d(k,l)$ on pairs $i\ne j$, where the coefficient $c_{ij,kl}$ depends only on the size of $\{i,j\}\cap\{k,l\}$ and on whether $\{k,l\}=\{i,j\}$. Call $Q$ consistent if for every unrooted binary tree with all edge lengths strictly positive and its tree metric $d$, every minimizing pair is a cherry.

**Theorem (Bryant, 2005).** Under the hypotheses above, $Q$ is consistent if and only if there are $\alpha>0$ and $\beta\in\mathbb R$ such that for all $d$ and all pairs

$$
Q_d(i,j)=\alpha\Big[(n-2)\,d(i,j)-\sum_{k}d(i,k)-\sum_{k}d(j,k)\Big]+\beta\sum_{k<l}d(k,l).
$$

The bracket is the neighbor-joining Q-criterion; the term with $\beta$ does not depend on the pair. That the NJ criterion selects a cherry on tree metrics is the known correctness result linked below; the content here is uniqueness. Positivity of internal edges is necessary: with a zero-length internal edge all pairs of a four-leaf star tie.

## Depends on

- [On a tree metric, a pair of taxa minimizing the Q-criterion is a cherry](../../distance-methods/neighbor-joining/exists-adj-adj-of-q-criterion-min.md)

## Proof depends on

- [On a tree metric, a pair of taxa minimizing the Q-criterion is a cherry](../../distance-methods/neighbor-joining/exists-adj-adj-of-q-criterion-min.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Agglomerative selection criteria as linear functionals of dissimilarities.
2. Symmetry reduction to a few coefficients.
3. Consistency on tree metrics forces the NJ coefficients.

## Sources

- [D. Bryant, *On the Uniqueness of the Selection Criterion in Neighbor-Joining*, Journal of Classification (2005)](https://doi.org/10.1007/s00357-005-0003-x)

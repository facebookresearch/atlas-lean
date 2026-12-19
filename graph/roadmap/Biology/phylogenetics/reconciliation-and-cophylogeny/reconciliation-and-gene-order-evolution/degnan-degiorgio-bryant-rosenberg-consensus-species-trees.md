# Degnan-DeGiorgio-Bryant-Rosenberg consistency of consensus methods for species trees

When species trees are inferred as consensus trees of gene trees sampled under the multispecies coalescent, the rooted-triple consensus is statistically consistent, majority-rule consensus converges to a tree with only correct clades, and greedy consensus can be inconsistent.

Let $S$ be a rooted binary species tree with positive branch lengths in coalescent units, and let $g_1,\dots,g_k$ be independent rooted gene trees from the multispecies coalescent on $S$ with one lineage per species. Consider the rooted-triple consensus $R^\ast$, the majority-rule consensus $M_k$ and the greedy consensus $G_k$ of $g_1,\dots,g_k$.

**Theorem (Degnan–DeGiorgio–Bryant–Rosenberg, 2009).** Under the hypotheses above, as $k\to\infty$: $R^\ast$ equals $S$ with probability tending to $1$; with probability tending to $1$ every clade of $M_k$ is a clade of $S$; and there are species trees $S$ for which $\mathbb P(G_k=S)\to0$:

$$
\mathbb P(R^\ast_k=S)\to1,\qquad \mathbb P\big(\mathcal C(M_k)\subseteq\mathcal C(S)\big)\to1,\qquad \exists\,S:\ \mathbb P(G_k=S)\to0 .
$$

Consistency of $R^\ast$ rests on the fact that for every three species the gene-tree triple matching the species tree has probability greater than $1/3$, which exceeds each of the other two.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [Three-species concordance](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob-triple-matching.md)
- [The majority-rule consensus tree](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-tree-majority-splits-subset.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Consensus methods (strict, majority-rule, greedy, R*) applied to coalescent gene trees.
2. Rooted-triple probabilities under the multispecies coalescent favour the species-tree triple.
3. Consistency of R* and majority-rule properties; construction of inconsistency zones for greedy consensus.

## Sources

- [J. H. Degnan, M. DeGiorgio, D. Bryant and N. A. Rosenberg, *Properties of Consensus Methods for Inferring Species Trees from Gene Trees*, Systematic Biology (2009)](https://doi.org/10.1093/sysbio/syp008)

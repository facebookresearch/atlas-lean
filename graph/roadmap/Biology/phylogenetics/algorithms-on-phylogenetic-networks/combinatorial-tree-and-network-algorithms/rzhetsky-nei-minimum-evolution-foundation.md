# Rzhetsky-Nei theoretical foundation of the minimum-evolution method

With ordinary least-squares branch lengths and unbiased distance estimates, the expected total length of the true tree is strictly smaller than that of every other topology; if the estimates also converge in probability, the minimum-evolution choice of topology is consistent.

Let $T^\ast$ be an unrooted binary tree on $n\ge4$ taxa with positive edge lengths and tree metric $d^\ast$. Let $\widehat d$ be random distance estimates with $\mathbb E\,\widehat d(x,y)=d^\ast(x,y)$ for all pairs. For a topology $T$ let $S_T(\widehat d)=\sum_{e}\ell^{\mathrm{OLS}}_e(T,\widehat d)$ be the sum of its ordinary least-squares edge lengths.

**Theorem (Rzhetsky–Nei, 1993).** Under the hypotheses above, for every unrooted binary topology $T\ne T^\ast$ on the same taxa the first inequality below holds; if moreover $\widehat d\to d^\ast$ in probability as the data grow, then the topology minimizing $S_T(\widehat d)$ equals $T^\ast$ with probability tending to $1$:

$$
\mathbb E\,S_{T^\ast}(\widehat d)=\sum_{e\in T^\ast}\ell_e<\mathbb E\,S_T(\widehat d),\qquad \widehat d\xrightarrow{\ \mathbb P\ }d^\ast\ \implies\ \mathbb P\Big(\operatorname*{arg\,min}_T S_T(\widehat d)=T^\ast\Big)\to1 .
$$

Since $S_T$ is linear in the distances, $\mathbb E\,S_T(\widehat d)=S_T(d^\ast)$, so the first inequality concerns least-squares fits of the exact tree metric; the consistency statement follows because there are finitely many topologies and each $S_T$ is continuous. Unbiasedness alone does not give consistency.

## Depends on

None.

## Proof depends on

- [Mihaescu-Pachter combinatorics of least-squares trees](../../phylogenetic-invariants/algebraic-and-geometric-phylogenetics/mihaescu-pachter-combinatorics-least-squares-trees.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. OLS branch-length estimation on a fixed topology.
2. Expected tree length as a linear function of expected distances.
3. Comparison of true and alternative topologies proving consistency.

## Sources

- [A. Rzhetsky and M. Nei, *Theoretical foundation of the minimum-evolution method of phylogenetic inference.*, Molecular Biology and Evolution (1993)](https://doi.org/10.1093/oxfordjournals.molbev.a040056)

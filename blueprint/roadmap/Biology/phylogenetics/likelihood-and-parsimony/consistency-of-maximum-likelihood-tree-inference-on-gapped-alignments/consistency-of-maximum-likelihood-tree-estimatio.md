# Consistency of maximum-likelihood tree estimation on ungapped alignments

This page asks whether maximum-likelihood tree estimation recovers the tree that generated an ungapped alignment, with its edge lengths. The setting is the Jukes–Cantor model, and the question is what happens as the number of alignment columns grows.

Let $N = \{1, \dots, n\}$ be a set of taxa. A phylogenetic tree $T$ on $N$ (not necessarily binary) has leaves labelled bijectively by $N$ and a **positive** length on every edge; $d_T(a, b)$ is the path length between leaves $a, b$. On such trees,

$$D(T_1, T_2) = \max_{a, b \in N} \big| d_{T_1}(a, b) - d_{T_2}(a, b) \big|$$

is a metric (positivity of edge lengths is needed: with zero-length edges, distinct topologies can be at distance $0$).

Sites evolve independently along the true tree $T^*$ under the Jukes–Cantor substitution model. An ungapped alignment $A_m$ generated from $T^*$ has $m$ columns, the $j$-th written $A_m[\ast, j]$; its normalized log-likelihood under $T$ is $L(A_m \mid T) = \frac{1}{m}\sum_{j=1}^m \log \Pr[A_m[\ast, j] \mid T]$, and $\mathrm{ML}(A_m) = \arg\max_T L(A_m \mid T)$ is the maximum-likelihood tree.

**Theorem.** $D(\mathrm{ML}(A_m), T^*) \to 0$ with probability $1$ as $m \to \infty$.

## Expansion

If the maximizer lay at distance more than $\epsilon$ from $T^*$, its likelihood would be at least that of $T^*$. The lemma [Uniform separation of likelihood on ungapped alignments](uniform-separation-of-likelihood-on-ungapped-ali.md) makes this event's probability vanish for every $\epsilon$, which gives the theorem.

## Sources

- J. Truszkowski and N. Goldman, "Maximum likelihood phylogenetic inference is consistent on multiple sequence alignments, with or without gaps", Systematic Biology 65(2) (2016), 328–333, Preliminaries, Theorem 1, <https://doi.org/10.1093/sysbio/syv089> (PMC4748752).

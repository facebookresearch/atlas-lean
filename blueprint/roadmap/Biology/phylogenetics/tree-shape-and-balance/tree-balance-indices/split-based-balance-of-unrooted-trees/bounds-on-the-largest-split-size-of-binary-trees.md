# Bounds on the largest split size of binary trees

This page looks at the largest size of a non-trivial split in a binary unrooted phylogenetic tree on $n$ leaves. It asks between which values this largest size can lie.

**Setting.** Let $n \ge 4$, let $X = \{1,\ldots,n\}$ and let $\mathcal T_n^2$ be the set of binary unrooted phylogenetic trees on $X$. These are connected acyclic graphs whose leaves are labelled by $X$ and whose vertices all have degree 3 or 1. For $\tau \in \mathcal T_n^2$ the non-trivial splits are the bipartitions $A|B$ of $X$ induced by inner edges, with $|A|,|B| \ge 2$. Their size is $\lVert A|B \rVert = \min(|A|,|B|)$, and $\tau$ has exactly $n-3$ of them. The split size sequence $s(\tau) \in \mathbb{N}^{n-3}$ lists these sizes in increasing order, so $s(\tau)_{n-3}$ is the largest split size. $\lceil x \rceil$ is the smallest integer not below $x$, and $\lfloor x \rfloor$ is the largest integer not above $x$.

**Lemma.** For $\tau \in \mathcal T_n^2$, $n \ge 4$, the largest split size satisfies $\lceil n/3 \rceil \le s(\tau)_{n-3} \le \lfloor n/2 \rfloor$.

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Section 4, Lemma 5, <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.

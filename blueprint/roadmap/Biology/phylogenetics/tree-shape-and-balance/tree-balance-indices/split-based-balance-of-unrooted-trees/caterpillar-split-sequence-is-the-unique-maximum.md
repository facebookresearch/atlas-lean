# Caterpillar split sequence is the unique maximum

This page looks at the set of all sorted split-size lists of binary unrooted phylogenetic trees on $n$ leaves, ordered coordinatewise. It asks which list is largest in this order and which trees give it.

**Setting.** Let $n \ge 6$, let $X = \{1,\ldots,n\}$ and let $\mathcal T_n^2$ be the set of binary unrooted phylogenetic trees on $X$. These are connected acyclic graphs whose leaves are labelled by $X$ and whose vertices all have degree 3 or 1. For $\tau \in \mathcal T_n^2$ the non-trivial splits are the bipartitions $A|B$ of $X$ induced by inner edges, with $|A|,|B| \ge 2$. Their size is $\lVert A|B \rVert = \min(|A|,|B|)$, and $\tau$ has exactly $n-3$ of them. The **split size sequence** $s(\tau) \in \mathbb{N}^{n-3}$ lists these sizes in increasing order. Write $\tau \prec \tau'$ if $s(\tau)_i \le s(\tau')_i$ for all $i = 1,\ldots,n-3$. The split size sequences are the elements of $\mathcal S_n = \{s(\tau) : \tau \in \mathcal T_n^2\}$, ordered by $\prec$. A maximum is an element of $\mathcal S_n$ that no other element of $\mathcal S_n$ exceeds in this order. A *caterpillar* is a binary tree with two leaves, say $1$ and $n$, such that every vertex lies on the path from $1$ to $n$ or is adjacent to it. The caterpillar sequence is the split size sequence of a caterpillar. $\lfloor x \rfloor$ is the largest integer not above $x$.

**Theorem.** The unique maximum of the split size sequences under $\prec$ is the caterpillar sequence $s(\tau)_i = \lfloor (i+3)/2 \rfloor$, for $i = 1,\ldots,n-3$.

## Expansion

The caterpillar has split sizes $2,2,3,3,\ldots$, as large as possible coordinatewise.

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Section 4, Theorem 3, <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.

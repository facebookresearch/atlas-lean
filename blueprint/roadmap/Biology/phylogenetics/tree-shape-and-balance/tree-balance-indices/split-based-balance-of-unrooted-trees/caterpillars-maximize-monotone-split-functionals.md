# Caterpillars maximize monotone split functionals

This page scores unrooted phylogenetic trees by adding up a weight of the size of each non-trivial split. It asks which trees on $n$ leaves give the largest score when the weight does not decrease as the split size grows.

**Setting.** Let $n \ge 6$, let $X = \{1,\ldots,n\}$ and let $\mathcal T_n$ be the set of unrooted phylogenetic trees on $X$. These are connected acyclic graphs whose leaves are labelled by $X$ and in which every inner (non-leaf) vertex has degree at least 3. A tree with a vertex of degree 2 has the same splits as the tree obtained by suppressing that vertex, so this loses nothing. A tree is binary if every vertex has degree 3 (inner vertices) or degree 1 (leaves). For $\tau \in \mathcal T_n$ let $\Sigma^*(\tau)$ be its non-trivial splits $A|B$. These are the bipartitions of $X$ induced by the inner edges of $\tau$, with $|A|,|B| \ge 2$. The size of a split is $\lVert A|B \rVert = \min(|A|,|B|)$, and a cherry is a non-trivial split of size 2. Let $\mathbb{R}_+$ be the set of non-negative real numbers. For $f : \{2,\ldots,\lfloor n/2 \rfloor\} \to \mathbb{R}_+$ define

$$\Phi_f(\tau) = \sum_{\sigma \in \Sigma^*(\tau)} f(\lVert \sigma \rVert).$$

The function $f$ is non-decreasing if $f(k) \le f(k')$ whenever $k < k'$. It is strictly increasing if $f(k) < f(k')$ whenever $k < k'$. A *caterpillar* is a binary tree with two leaves, say $1$ and $n$, such that every vertex lies on the path from $1$ to $n$ or is adjacent to it. A maximizer is a tree $\tau \in \mathcal T_n$ with $\Phi_f(\tau) \ge \Phi_f(\tau')$ for all $\tau' \in \mathcal T_n$.

**Theorem.** If $f$ is non-decreasing, every caterpillar $\tau_c$ satisfies $\Phi_f(\tau_c) \ge \Phi_f(\tau)$ for all $\tau \in \mathcal T_n$; if $f$ is strictly increasing and $f(2) > 0$, every maximizer is a caterpillar.

The condition $f(2) > 0$ is needed. If $f(2) = 0$, contracting the two cherry edges of a caterpillar gives a non-binary maximizer.

## Expansion

Balanced trees carry many small splits (cherries), so they give smaller values of $\Phi_f$. Many classical indices are special cases. The choice $f(k) = k(n-k)$ gives $\sum |A||B|$, which is closely related to the Wiener index. The choice $f = \mathbf 1\{k=2\}$, which is 1 when $k = 2$ and 0 otherwise, counts cherries, and caterpillars minimize that count at two.

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Section 3, Theorem 1, <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.

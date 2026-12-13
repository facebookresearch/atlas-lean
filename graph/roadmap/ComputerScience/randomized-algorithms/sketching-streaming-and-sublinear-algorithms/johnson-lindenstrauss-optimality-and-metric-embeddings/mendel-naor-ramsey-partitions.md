# Mendel–Naor Ramsey partitions and the metric Ramsey theorem

Every n-point metric space contains a subset of at least n^(1 - 1/k) points that embeds into an ultrametric with distortion at most 128k; the same Ramsey partitions give approximate distance oracles with constant query time.

**Theorem (Mendel and Naor, 2007).** For metric spaces $(X, d_X)$ and $(Y, d_Y)$ with $|X| \ge 2$, an injective map $f : X \to Y$ has *distortion* $\sup_{x \ne y} \frac{d_Y(f(x), f(y))}{d_X(x, y)} \cdot \sup_{x \ne y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$, and $c_Y(X)$ denotes the least distortion of an embedding of $X$ into $Y$; by convention every map from a space with at most one point has distortion $1$. (i) For every real $k > 1$ and every metric space $(X, d_X)$ with $n \ge 1$ points there is a subset $Y \subseteq X$ with $|Y| \ge n^{1 - 1/k}$ such that $(Y, d_X)$ embeds into an ultrametric with distortion at most $128k$. (ii) There is an absolute constant $C$ such that for every real $k > 1$ and every metric space $(X, d_X)$ with $n \ge 2$ points, given by its distance matrix, a randomized preprocessing algorithm with expected running time $O(n^{2 + 1/k} \log n)$ builds a data structure of expected size $O(n^{1 + 1/k})$ that, for every query pair $x, y \in X$, deterministically returns in $O(1)$ time a number $E(x, y)$ with $d_X(x, y) \le E(x, y) \le C k\, d_X(x, y)$. Here the query time is a universal constant, independent of $n$ and $k$, in the RAM model used by the source: unit-cost operations on machine words of $O(\log n)$ bits and on the stored distances (a unit-cost floating-point word RAM suffices).

Part (i) is the source's Theorem 1.1 with $\varepsilon = 1/k \in (0, 1)$, which asserts distortion at most $128/\varepsilon$; when $n^{1-1/k} \le 1$ a one-point subset has distortion $1$ by the convention above. Part (ii) is its Theorem 1.2; the size bound is an expectation, as in the source's proof.

## Expansion

A *partition tree* of $X$ (normalized to diameter $1$) is a sequence of partitions $\mathcal{P}_0 = \{X\}, \mathcal{P}_1, \dots$ with $\mathcal{P}_{j+1}$ refining $\mathcal{P}_j$ and clusters of $\mathcal{P}_j$ of diameter at most $8^{-j}$. A random partition tree is *completely $\beta$-padded with exponent $\gamma$* if every point $x$ satisfies, with probability at least $n^{-\gamma}$, that for all $j$ the ball of radius $\beta 8^{-j}$ around $x$ lies in the cluster of $x$ in $\mathcal{P}_j$. The source shows (Lemma 2.1) that such a distribution yields $Y$ with $|Y| \ge n^{1-\gamma}$ that is $8/\beta$-equivalent to an ultrametric: the expected number of completely padded points is at least $n^{1-\gamma}$, and on padded points the ultrametric $\rho(x, y) = 8^{-j}$, with $j$ the last level at which $x, y$ share a cluster, is within factor $8/\beta$ of $d_X$. It then constructs (Theorem 3.2), for every $\alpha > 1$, completely $1/\alpha$-padded random partition trees with exponent $16/\alpha$, by applying at every scale independent Calinescu–Karloff–Rabani random partitions and analysing a telescoping product of local growth ratios $|B(x, \cdot)|$. With $\alpha = 16k$ this gives exponent $1/k$ and distortion $8 \alpha = 128k$.

For the oracle (Lemma 4.2, stochastic Ramsey chains), repeat: sample a padded tree on the remaining set $X_j$, let $Y_j$ be its padded points, store an ultrametric $\rho_j$ that dominates $d_X$ on $X_j$ and is within $O(k)$ of $d_X$ on pairs with a point of $Y_j$, and set $X_{j+1} = X_j \setminus Y_j$. Each round removes an expected $|X_j|^{1 - 1/k}$ points, so the expected total storage of the $\rho_j$, kept as hierarchically well-separated trees with constant-time lowest-common-ancestor structures, is $O(n^{1+1/k})$. A query $(x, y)$ looks up the round $j$ in which $x$ was removed and returns the label of the lowest common ancestor of $x$ and $y$ in the tree of $\rho_j$.

Key unstated prerequisites needed before this node is ready for formalization:

- Ultrametrics, hierarchically well-separated trees and their constant-time lowest-common-ancestor labels
- Calinescu–Karloff–Rabani random partitions and padding probabilities via local growth ratios
- Completely padded random partition trees and the subset-extraction lemma
- Distortion of metric embeddings, with the convention for spaces of at most one point

## Depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](bi-lipschitz-distortion-of-metric-embeddings.md)
- [Hierarchically separated trees](../../../online-algorithms/metrical-task-systems-and-hst-embeddings/hierarchically-separated-tree.md)
- [Fakcharoenphol-Rao-Talwar O(log n) expected-stretch tree embeddings](frt-logarithmic-stretch-tree-embedding.md)

## Proof depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](bi-lipschitz-distortion-of-metric-embeddings.md)
- [Hierarchically separated trees](../../../online-algorithms/metrical-task-systems-and-hst-embeddings/hierarchically-separated-tree.md)
- [Fakcharoenphol-Rao-Talwar O(log n) expected-stretch tree embeddings](frt-logarithmic-stretch-tree-embedding.md)

## Sources

- M. Mendel and A. Naor, "Ramsey partitions and proximity data structures", *Journal of the European Mathematical Society* 9(2) (2007), 253–275, [https://doi.org/10.4171/jems/79](https://doi.org/10.4171/jems/79) (Theorem 1.1 (metric Ramsey theorem with distortion $128/\varepsilon$), Lemma 2.1, Theorem 3.2, Theorem 1.2 and Lemma 4.2 (distance oracles)).

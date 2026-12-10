# IPL mean and variance of random $k$-regular trees

This page is about the internal path length of a large $k$-regular tree chosen uniformly at random. It answers how the mean and the variance of this path length grow with the number of internal nodes of the tree.

**Setting.** Let $T$ be a rooted tree with root $\circ$ and internal nodes $I$ (the root $\circ$ counts as an internal node). $T$ is $k$-regular ($k \ge 2$) if every non-root internal node has $k$ children (the root is planted: it has degree one). The depth of a node $v$ is the number of edges on the path from $\circ$ to $v$. The **internal path length** of $T$ is $\mathrm{IPL}(T) = \sum_{v \in I}\mathrm{depth}(v)$. A uniformly random $k$-regular tree with $|I|$ internal nodes is drawn with equal probability from the $k$-regular trees with $|I|$ internal nodes. Edge lengths play no role. $\mathbb E$ and $\mathbb V$ denote expectation and variance. $O(|I|^{-1/2})$ denotes a quantity bounded by a constant times $|I|^{-1/2}$ as $|I| \to \infty$.

**Theorem.** For a uniformly random $k$-regular tree with $|I|$ internal nodes,
$$\mathbb E[\mathrm{IPL}(T)] = \sqrt{\frac{\pi k|I|^3}{2(k-1)}}\,\big(1 + O(|I|^{-1/2})\big), \qquad \mathbb V[\mathrm{IPL}(T)] = \frac{k}{2(k-1)}\Big(\frac{10}{3} - \pi\Big)|I|^3\big(1 + O(|I|^{-1/2})\big).$$

## Proof sketch

The generating function $Q(z)$ of $k$-regular trees, with $z$ marking internal nodes, satisfies $Q = 1 + zQ^k$-type equations. It has a square-root singularity at $z_k = (k-1)^{k-1}/k^k$, and singularity analysis gives the $|I|^{3/2}$ mean and $|I|^3$ variance.

## Sources

- S. P. Svihla, M. E. Lladser, "Sparsification of Phylogenetic Covariance Matrices of k-Regular Trees", in C. Mailler and S. Wild (eds.), *35th International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms (AofA 2024)*, LIPIcs 302, Schloss Dagstuhl, 2024, 4:1–4:17, <https://doi.org/10.4230/LIPIcs.AofA.2024.4>. Preprint version: arXiv:2405.17847 (2024), Theorem 3.2 (Section 3.2), <https://doi.org/10.48550/arXiv.2405.17847>.

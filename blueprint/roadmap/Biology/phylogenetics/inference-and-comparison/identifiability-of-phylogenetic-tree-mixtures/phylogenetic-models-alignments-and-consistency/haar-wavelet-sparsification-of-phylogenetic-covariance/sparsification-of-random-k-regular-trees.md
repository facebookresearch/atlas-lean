# Sparsification of random $k$-regular trees

This page is about the phylogenetic covariance matrix of a large, uniformly random $k$-regular tree, written in the basis of the Haar-like wavelets of the tree. It answers whether the fraction of vanishing entries in that basis tends to one as the tree grows.

**Setting.** Let $T$ be a rooted tree with root $\circ$, leaf set $L$, internal nodes $I$ (the root $\circ$ counts as an internal node) and edge lengths $\ell : E \to \mathbb R_+$. $T$ is $k$-regular ($k \ge 2$) if every non-root internal node has $k$children (the root is planted: it has degree one), so $|L| = 1 + (k-1)(|I|-1)$. For nodes $u, v$, $[u,v]$ is the set of edges on the path from $u$ to $v$, and $i \wedge j$ is the least common ancestor of $i$ and $j$. For a node $v$, $L(v)$ is the set of leaves below $v$. The **phylogenetic covariance matrix** is

$$C(i,j) = \sum_{e \in [i\wedge j,\,\circ]}\ell(e), \qquad i, j \in L,$$

the shared root-to-leaf branch length (the covariance of a Brownian trait on $T$). The depth of a node $v$ is the number of edges on the path from $\circ$ to $v$. The **internal path length** of $T$ is $\mathrm{IPL}(T) = \sum_{v \in I}\mathrm{depth}(v)$.

**Haar-like wavelets.** Let $\phi_\circ \equiv |L|^{-1/2}$. For an internal node $v \ne \circ$ with children $v_1, \dots, v_k$ and $1 \le n < k$, let $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$ and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$, and set

$$\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} - \sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})}.$$

Here $\mathbf 1_A$ is the indicator function of a set $A \subseteq L$. These $|L|$ functions form an orthonormal basis of $\mathbb R^L$. Let $\Phi$ be the matrix with these columns, and let $\Phi^\top$ be its transpose.

**Random trees.** A uniformly random $k$-regular tree with $|I|$ internal nodes is drawn with equal probability from the $k$-regular trees with $|I|$ internal nodes. $\mathrm{IPL}(T) = O_P(|I|^{3/2})$ means that for every $\varepsilon > 0$ there is an $M$ with $\mathbb P(\mathrm{IPL}(T) > M|I|^{3/2}) < \varepsilon$ for all $|I|$. $\zeta \to 1$ in probability means that $\mathbb P(\zeta > 1 - \varepsilon) \to 1$ for every $\varepsilon > 0$.

**Theorem.** Let $T$ be a uniformly random $k$-regular tree with $|I|$ internal nodes, $C$ its phylogenetic covariance matrix, $\Phi$ the matrix of its Haar-like wavelets, and $\zeta$ the fraction of vanishing entries of $\Phi^\top C\Phi$. Then $\mathrm{IPL}(T) = O_P(|I|^{3/2})$ and, for every $k \ge 2$, $\zeta \to 1$ in probability as $|I| \to \infty$.

## Proof sketch

The mean of $\mathrm{IPL}(T)$ is of order $|I|^{3/2}$ and its variance is of order $|I|^3$ ([IPL mean and variance of random $k$-regular trees](ipl-mean-and-variance-of-random-k-regular-trees.md)). So $\mathrm{IPL}(T) \ll |I|^2$ with probability tending to one, and the sparsity bound ([Wavelet sparsity bound via internal path length](wavelet-sparsity-bound-via-internal-path-length.md)) gives $\zeta \to 1$. The covariance matrix can therefore be diagonalized up to a vanishing fraction of entries using two post-order traversals, without storing $C$.

## Sources

- S. P. Svihla, M. E. Lladser, "Sparsification of Phylogenetic Covariance Matrices of k-Regular Trees", in C. Mailler and S. Wild (eds.), *35th International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms (AofA 2024)*, LIPIcs 302, Schloss Dagstuhl, 2024, 4:1–4:17, <https://doi.org/10.4230/LIPIcs.AofA.2024.4>. Preprint version: arXiv:2405.17847 (2024), Corollary 3.3 (Section 3.3), <https://doi.org/10.48550/arXiv.2405.17847>.

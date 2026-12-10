# Wavelet sparsity bound via internal path length

This page is about how many entries of the phylogenetic covariance matrix of a $k$-regular tree vanish after a change of basis to the Haar-like wavelets of the tree. It answers how the size and the internal path length of the tree control this fraction.

**Setting.** Let $T$ be a rooted tree with root $\circ$, leaf set $L$, internal nodes $I$ (the root $\circ$ counts as an internal node) and edge lengths $\ell : E \to \mathbb R_+$. $T$ is $k$-regular ($k \ge 2$) if every non-root internal node has $k$ children (the root is planted: it has degree one), so $|L| = 1 + (k-1)(|I|-1)$. For nodes $u, v$, $[u,v]$ is the set of edges on the path from $u$ to $v$, and $i \wedge j$ is the least common ancestor of $i$ and $j$. For a node $v$, $L(v)$ is the set of leaves below $v$. The **phylogenetic covariance matrix** is

$$C(i,j) = \sum_{e \in [i\wedge j,\,\circ]}\ell(e), \qquad i, j \in L,$$

the shared root-to-leaf branch length (the covariance of a Brownian trait on $T$). The depth of a node $v$ is the number of edges on the path from $\circ$ to $v$. The **internal path length** of $T$ is $\mathrm{IPL}(T) = \sum_{v \in I}\mathrm{depth}(v)$.

**Haar-like wavelets.** Let $\phi_\circ \equiv |L|^{-1/2}$. For an internal node $v \ne \circ$ with children $v_1, \dots, v_k$ and $1 \le n < k$, let $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$ and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$, and set

$$\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} - \sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})}.$$

Here $\mathbf 1_A$ is the indicator function of a set $A \subseteq L$. These $|L|$ functions form an orthonormal basis of $\mathbb R^L$. Let $\Phi$ be the matrix with these columns, and let $\Phi^\top$ be its transpose.

**Asymptotic notation.** For trees with $|I| \to \infty$, $\mathrm{IPL}(T) \ll |I|^2$ means $\mathrm{IPL}(T)/|I|^2 \to 0$, and $o(1)$ denotes a quantity that tends to $0$.

**Theorem.** Let $\zeta$ be the fraction of vanishing entries of $\Phi^\top C\Phi$ and $\mathrm{IPL}(T)$ the internal path length of $T$. Then
$$1 - \zeta \le \frac{(k-1)^2}{|I|} + 2(k-1)^2\frac{\mathrm{IPL}(T)}{|I|^2}.$$
In particular $\zeta = 1 - o(1)$ whenever $\mathrm{IPL}(T) \ll |I|^2$.

## Proof sketch

By [Covariance acts diagonally on Haar-like wavelets](covariance-acts-diagonally-on-haar-like-wavelets.md), $C\psi$ is supported in the support of $\psi$ for every wavelet $\psi$. Consequently $\langle\phi', C\phi\rangle$ vanishes unless the supports of the wavelets $\phi$ and $\phi'$ are nested along a root path. The number of such pairs is controlled by the sum of depths of internal nodes, the internal path length.

## Sources

- S. P. Svihla, M. E. Lladser, "Sparsification of Phylogenetic Covariance Matrices of k-Regular Trees", in C. Mailler and S. Wild (eds.), *35th International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms (AofA 2024)*, LIPIcs 302, Schloss Dagstuhl, 2024, 4:1–4:17, <https://doi.org/10.4230/LIPIcs.AofA.2024.4>. Preprint version: arXiv:2405.17847 (2024), Theorem 3.1 and Corollary 3.1 (Section 3), <https://doi.org/10.48550/arXiv.2405.17847>.

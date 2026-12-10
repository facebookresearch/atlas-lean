# Covariance acts diagonally on Haar-like wavelets

This page is about how the phylogenetic covariance matrix of a $k$-regular tree acts on the Haar-like wavelets of that tree. It answers the question of what $C\psi$ is when $\psi$ is one of these wavelets.

**Setting.** Let $T$ be a rooted tree with root $\circ$, leaf set $L$, internal nodes $I$ (the root $\circ$ counts as an internal node) and edge lengths $\ell : E \to \mathbb R_+$. $T$ is $k$-regular ($k \ge 2$) if every non-root internal node has $k$ children (the root is planted: it has degree one). For nodes $u, v$, $[u,v]$ is the set of edges on the path from $u$ to $v$, and $i \wedge j$ is the least common ancestor of $i$ and $j$. For a node $v$, $L(v)$ is the set of leaves below $v$. The **phylogenetic covariance matrix** is

$$C(i,j) = \sum_{e \in [i\wedge j,\,\circ]}\ell(e), \qquad i, j \in L,$$

the shared root-to-leaf branch length (the covariance of a Brownian trait on $T$). The **trace length** of an edge is $\ell^*(e) = |L(e)|\,\ell(e)$, with $L(e)$ the leaves below $e$, and $\ell^*(u,v) = \sum_{e\in[u,v]}\ell^*(e)$. $\ell^*(L,v)$ is the vector with entries $\ell^*(i,v)$ for $i \in L$, and $\mathrm{diag}(\ell^*(L,v))$ is the diagonal matrix with these entries.

**Haar-like wavelets.** Let $\phi_\circ \equiv |L|^{-1/2}$. It is the wavelet associated with $\circ$. For an internal node $v \ne \circ$ with children $v_1, \dots, v_k$ and $1 \le n < k$, let $L_{v,n} = L(v_1) \cup \dots \cup L(v_n)$ and $L^+_{v,n} = L_{v,n} \cup L(v_{n+1})$, and set

$$\phi_{v,n} = \sqrt{\frac{|L(v_{n+1})|}{|L_{v,n}|\,|L^+_{v,n}|}}\,\mathbf 1_{L_{v,n}} - \sqrt{\frac{|L_{v,n}|}{|L(v_{n+1})|\,|L^+_{v,n}|}}\,\mathbf 1_{L(v_{n+1})}.$$

Here $\mathbf 1_A$ is the indicator function of a set $A \subseteq L$. The functions $\phi_{v,n}$, $1 \le n < k$, are the wavelets associated with $v$.

**Theorem.** If $\psi$ is a Haar-like wavelet associated with $v \in I$, then $C\psi = \mathrm{diag}(\ell^*(L, v))\,\psi$, i.e. $(C\psi)(i) = \ell^*(i,v)\psi(i)$ for every leaf $i$.

## Proof sketch

A wavelet at $v$ is constant on the leaf sets of the children of $v$ and has mean zero, so in $C\psi$ all contributions from edges above $v$ cancel. Only the branch lengths inside the clade of $v$ survive, weighted by subtree sizes, which is the trace length $\ell^*$.

## Sources

- S. P. Svihla, M. E. Lladser, "Sparsification of Phylogenetic Covariance Matrices of k-Regular Trees", in C. Mailler and S. Wild (eds.), *35th International Conference on Probabilistic, Combinatorial and Asymptotic Methods for the Analysis of Algorithms (AofA 2024)*, LIPIcs 302, Schloss Dagstuhl, 2024, 4:1–4:17, <https://doi.org/10.4230/LIPIcs.AofA.2024.4>. Preprint version: arXiv:2405.17847 (2024), Theorem 2.1 (Section 2), <https://doi.org/10.48550/arXiv.2405.17847>.

# B2 index of a tree as a branching sum

This page treats the $B_2$ index of a finite rooted tree. It asks how the index can be written through the out-degrees of the internal vertices of the tree and the chance that the walk reaches each of them.

Let $\mathbf{t}$ be a finite rooted tree, with its edges directed away from the root and its leaves $\mathcal{L}(\mathbf{t})$ the vertices with no children. The *directed random walk* on $\mathbf{t}$ starts at the root and at each step moves to a uniformly chosen child of its current vertex until it reaches a leaf. Writing $p_\ell$ for the probability that it ends at leaf $\ell$, the $B_2$ index of $\mathbf{t}$ is the Shannon entropy (in bits) of this exit distribution, $B_2(\mathbf{t}) = -\sum_{\ell \in \mathcal{L}(\mathbf{t})} p_\ell \log_2 p_\ell$.

**Proposition.** Let $\mathbf{t}$ be a finite rooted tree. Then $B_2(\mathbf{t}) = \sum_{v \text{ internal}} p_v \log_2 d^+(v)$, the sum over the internal (non-leaf) vertices $v$, where $d^+(v) \ge 1$ is the out-degree of $v$ and $p_v = \prod_u d^+(u)^{-1}$ over the vertices $u$ strictly above $v$ on its root path; leaves contribute no branching entropy.

## Sources

- François Bienvenu, Jean-Jil Duchamps, Michael Fuchs and Tsan-Cheng Yu, "The $B_2$ index of galled trees", Advances in Applied Probability (2026), 1–44, <https://doi.org/10.1017/apr.2026.10070>; numbering as in arXiv:2407.19454v2: Corollary A.26.

# Selector overlap under deterministic SDP centrality

Let $d,k\ge 1$ be integers, let $Z=(Z_1,\ldots,Z_k)\in(\mathbb R^d)^k$, let $\mu\in\mathbb R^d$, and let $\rho>0$. Use pairwise distinct matrix labels $0,b_1,\ldots,b_k,v_1,\ldots,v_d$. For a matrix $X$ on these labels, put $w_i(X)=(X_{b_i,v_j})_{j=1}^d$. In the degree-2 centrality SDP at center $z\in\mathbb R^d$ and threshold $r>0$, maximize $\sum_{i=1}^k X_{b_i,b_i}$ over real symmetric positive semidefinite matrices $X$ with $X_{00}=1$, $X_{0,b_i}=X_{b_i,b_i}$ for $1\le i\le k$, and $\sum_{j=1}^d X_{v_j,v_j}=1$, subject to $\langle w_i(X),Z_i-z\rangle\ge rX_{b_i,b_i}$ for $1\le i\le k$. Here $\langle\cdot,\cdot\rangle$ is the Euclidean inner product. Suppose the optimum at $(z,r)=(\mu,\rho)$ is at most $k/20$. For any real symmetric positive semidefinite $X$ satisfying the constant-entry, selector, and direction-trace equalities above and $\sum_{i=1}^k X_{b_i,b_i}\ge 9k/10$, the set $\{i\in\{1,\ldots,k\}:\langle w_i(X),Z_i-\mu\rangle<\rho X_{b_i,b_i}\}$ has at least $17k/20$ elements, and the set $\{i\in\{1,\ldots,k\}:X_{b_i,b_i}\ge 17/20\}$ has at least $k/3$ elements.

## Depends on

- [Hopkins' degree-2 centrality SDP and certifiable centrality](hopkins-sos-sdp-robust-mean-relaxation.md)

## Proof depends on

None.

## Sources

- Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett, "Fast Mean Estimation with Sub-Gaussian Rates", Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806, Section 4.1 (MT), Assumption 2, Lemma 7, and Appendix C. https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf

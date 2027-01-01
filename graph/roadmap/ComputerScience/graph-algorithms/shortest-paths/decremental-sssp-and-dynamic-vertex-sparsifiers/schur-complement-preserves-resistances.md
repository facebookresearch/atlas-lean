# Laplacian Schur complements are Laplacians and preserve terminal effective resistances

Let $G=(V,E,w)$ be a finite connected undirected multigraph with positive real edge weights and Laplacian $L$. Parallel edges and loops are allowed. Loops contribute zero to the Laplacian. For a nonempty proper set $T$ of terminals, put $N=V\setminus T$ and write

$$
S=\mathrm{SC}(L,T)=L_{TT}-L_{TN}L_{NN}^{-1}L_{NT}
$$

for the [Schur complement onto the terminals](schur-complement-onto.md). Use [effective resistance](../../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/effective-resistance-and-electrical-networks/effective-resistance.md) with the reciprocal of zero conductance taken as zero, in particular when the two terminals coincide.

**Terminal graph.** There exists a finite connected multigraph $G_T$ on $T$ with positive real edge weights and Laplacian $S$ such that for all $u,v\in T$,

$$
R_{\mathrm{eff}}^{G}(u,v)=R_{\mathrm{eff}}^{G_T}(u,v).
$$

**Minimum energy.** For every $x\in\mathbb R^T$, writing $(x,y)$ for the vector equal to $x$ on $T$ and $y$ on $N$, the minimum is attained and satisfies

$$
x^\top S x=\min_{y\in\mathbb R^N}(x,y)^\top L(x,y).
$$

**Sparsifier bounds.** Let $0 < \varepsilon < 1$. For every finite multigraph $H$ on $T$ with nonnegative real edge weights whose Laplacian satisfies the [spectral vertex sparsifier](is-spectral-vertex-sparsifier.md) inequalities $(1-\varepsilon)S\preceq L_H\preceq(1+\varepsilon)S$ in the positive semidefinite order, and all $u,v\in T$,

$$
\frac{R_{\mathrm{eff}}^G(u,v)}{1+\varepsilon}\le R_{\mathrm{eff}}^H(u,v)\le\frac{R_{\mathrm{eff}}^G(u,v)}{1-\varepsilon}.
$$

For every such $H$ and every demand $b\in\mathbb R^T$ with $\sum_{t\in T} b_t=0$, let $\tilde b$ extend $b$ by zero on $N$. Writing $A^+$ for the Moore–Penrose inverse of $A$, the electrical energies satisfy

$$
\frac{\tilde b^\top L^+\tilde b}{1+\varepsilon}\le b^\top L_H^+ b\le\frac{\tilde b^\top L^+\tilde b}{1-\varepsilon}.
$$

## Remarks

The source's claims beyond the statement above.

Durfee, Gao, Goranci, and Peng give $1-\varepsilon$ and $1+\varepsilon$ as the lower and upper factors for terminal effective resistance, respectively, in Lemma 2.5 (not read; unverified).

## Sources

- Rasmus Kyng, Sushant Sachdeva, "Approximate Gaussian Elimination for Laplacians: Fast, Sparse, and Simple", FOCS (2016), arXiv:1605.02353 (not read; unverified).
- David Durfee, Yu Gao, Gramoz Goranci, Richard Peng, "Fully Dynamic Spectral Vertex Sparsifiers and Applications", STOC (2019), arXiv:1906.10530v1, Fact 2.2 and Lemma 2.5 (not read; unverified).

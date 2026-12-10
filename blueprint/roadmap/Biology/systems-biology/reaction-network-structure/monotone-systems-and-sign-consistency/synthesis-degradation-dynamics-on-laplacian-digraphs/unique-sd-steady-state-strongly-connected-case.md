# Unique SD steady state, strongly connected case

This page concerns the steady states of synthesis–degradation (SD) dynamics on a labeled digraph. It treats the case where the complementary digraph, which joins all synthesis and degradation edges at one extra vertex, is strongly connected. It asks whether a steady state exists, whether it is stable, and how spanning trees give it.

**Setting.** Let $G$ be a digraph on vertices $1,\dots,n$ (species or states) with non-negative edge labels: $e_{ij}>0$ labels an edge from $j$ to $i$, and $e_{ij}=0$ when there is no such edge. Its column-convention Laplacian $\mathcal L(G)$ has entries $(\mathcal L(G))_{ij}=e_{ij}$ for $i\ne j$ and $(\mathcal L(G))_{jj}=-\sum_{m\ne j}e_{mj}$, so $\mathbb 1^T\mathcal L(G)=0$ for the all-ones vector $\mathbb 1$. Add zeroth-order synthesis $\xrightarrow{s_i}i$ and first-order degradation $i\xrightarrow{d_i}$ at some vertices, with labels $s_i,d_i\ge0$ that are zero where the edge is absent. This gives the *synthesis–degradation (SD) dynamics*

$$\frac{d\mathbf x}{dt}=\mathcal L(G)\,\mathbf x-D\,\mathbf x+\mathbf s,\qquad D=\operatorname{diag}(d_i)\ne0,\ \ \mathbf s=(s_i)\ge0 ,$$

where $\mathbf x=(x_1,\dots,x_n)^T$ is the vector of concentrations at the vertices and $t$ is time. A *steady state* is a vector $\mathbf x$ at which the right-hand side vanishes. A steady state is *globally stable* when every solution converges to it as $t\to\infty$. The *complementary digraph* $G^\star$ adds one vertex $\star$ with edges $\star\xrightarrow{s_i}i$ and $i\xrightarrow{d_i}\star$ for the non-zero labels. A digraph is *strongly connected* when a directed path leads from every vertex to every other vertex. For an eigenvalue $\lambda$ of a matrix, $\operatorname{Re}\lambda$ is its real part. A *spanning tree* of $G^\star$ *rooted at* a vertex $k$ is a spanning subgraph that is a tree in which $k$ is the only vertex without outgoing edges. Its *weight* is the product of its edge labels. $\mathcal L(G^\star)$ is the Laplacian of $G^\star$, built from its edge labels by the same rule as $\mathcal L(G)$.

**Theorem.** If $G^\star$ is strongly connected, $F=\mathcal L(G)-D$ is non-singular with all eigenvalues in $\{\operatorname{Re}\lambda<0\}$, and there is a unique globally stable steady state
$$\mathbf x_{ES}=-(\mathcal L(G)-D)^{-1}\mathbf s,\qquad (\mathbf x_{ES})_i=\frac{(\boldsymbol\rho^{G^\star})_i}{(\boldsymbol\rho^{G^\star})_\star},$$
where $\boldsymbol\rho^{G^\star}$ is the Matrix-Tree kernel vector of $\mathcal L(G^\star)$ (entry $k$ is the total weight of spanning trees of $G^\star$ rooted at $k$). In particular synthesis and degradation balance, $\sum_id_ix_i=\sum_is_i$.

## Expansion

In the strongly connected case, every diagonal block of $F$ is a perturbed Laplacian of a strongly connected digraph and hence non-singular; applying Gershgorin's theorem to the columns of $F$ puts the spectrum in the closed left half-plane, and non-singularity removes $0$, so the shifted variable $\mathbf y=\mathbf x-\mathbf x_{ES}$ decays to zero. The graph formula follows because $(\mathbf x,1)$ is a steady state of the Laplacian dynamics on $G^\star$ exactly when $\mathbf x$ is an SD steady state, and the kernel of a strongly connected Laplacian is spanned by $\boldsymbol\rho^{G^\star}$; normalizing the $\star$ entry to $1$ fixes the scale.

This is Theorem 3.2 of the source, together with the graph formula and the balance identity derived with it.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Mirzaev, D. M. Bortz, *Analytical Equilibrium Solutions of Biochemical Systems with Synthesis and Degradation*, arXiv:1404.6477 (2014). <https://doi.org/10.48550/arXiv.1404.6477> — Theorem 3.2 and the strongly connected case of Section 3.

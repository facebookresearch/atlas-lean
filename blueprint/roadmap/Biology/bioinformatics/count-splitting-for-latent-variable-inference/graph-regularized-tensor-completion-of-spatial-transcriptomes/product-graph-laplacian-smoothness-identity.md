# Product-graph Laplacian smoothness identity

This page concerns the regularizer of a graph-regularized tensor completion model for spatial transcriptomes. The regularizer is the quadratic form of the Laplacian of the Cartesian product of a gene interaction graph and two spatial path graphs. The page asks what this quadratic form measures in terms of the entries of the tensor.

**Setting.** Spatial transcriptomics data form a tensor $\mathcal{T} \in \mathbb{R}^{n_p \times n_y \times n_x}_{\ge 0}$ (genes $\times$ array rows $\times$ array columns), and $\hat{\mathcal T} \in \mathbb{R}^{n_p \times n_y \times n_x}$ is the completed tensor that estimates it. Gene relations are given by a protein–protein interaction graph $G_p$, and spatial adjacency by path graphs $G_y$, $G_x$ along the two array axes. For $i \in \{p, y, x\}$ the graph $G_i = (V_i, E_i)$ has $n_i$ vertices, and $W_i$, $D_i$ and $L_i = D_i - W_i$ are its adjacency, degree and Laplacian matrices. The **Cartesian product graph** $G_{(x,y,p)}$ on $V_x \times V_y \times V_p$, with edge set $E(G_{(x,y,p)})$, joins two triples iff they differ in exactly one coordinate and that coordinate pair is an edge of the corresponding factor graph. Its Laplacian is the Kronecker sum

$$L_{(x,y,p)} = L_x \oplus L_y \oplus L_p = L_x \otimes I \otimes I + I \otimes L_y \otimes I + I \otimes I \otimes L_p ,$$

where $\otimes$ is the Kronecker product and $I$ is the identity matrix of matching size. The vector $\operatorname{vec}(\hat{\mathcal T}) \in \mathbb{R}^{n_x n_y n_p}$ rearranges $\hat{\mathcal T}$ and is indexed by the vertices of $G_{(x,y,p)}$. For a vertex $u = (u_x, u_y, u_p)$, $\hat{\mathcal T}_u$ is the entry of $\hat{\mathcal T}$ for gene $u_p$ at array row $u_y$ and array column $u_x$. The completion model adds the regularizer $\frac{\lambda}{2}\, \operatorname{vec}(\hat{\mathcal{T}})^\top L_{(x,y,p)}\, \operatorname{vec}(\hat{\mathcal{T}})$, with $\lambda \ge 0$, to its data-fit term.

**Proposition.** $\operatorname{vec}(\hat{\mathcal T})^\top L_{(x,y,p)} \operatorname{vec}(\hat{\mathcal T}) = \sum_{\{u,v\} \in E(G_{(x,y,p)})} (\hat{\mathcal T}_u - \hat{\mathcal T}_v)^2$, which penalizes differences between spatially adjacent spots for the same gene and between interacting genes at the same spot.

## Expansion

The Kronecker-sum form follows because an edge of the product graph changes one coordinate along an edge of one factor, so the Laplacian acts on each mode separately. The statement is the standard identity $z^\top L z = \sum_{\{u,v\} \in E}(z_u - z_v)^2$ for a graph Laplacian. Using the Cartesian rather than tensor or strong product keeps the regularization graph sparse, linking only entries that differ in one mode.

## Sources

- Z. Li, T. Song, J. Yong and R. Kuang, "Imputation of spatially-resolved transcriptomes by graph-regularized tensor completion", PLoS Computational Biology 17 (2021), e1008218, Materials and methods (discussion of the regularizer term in Eq. (2)), <https://doi.org/10.1371/journal.pcbi.1008218>, PMCID: PMC8055040.

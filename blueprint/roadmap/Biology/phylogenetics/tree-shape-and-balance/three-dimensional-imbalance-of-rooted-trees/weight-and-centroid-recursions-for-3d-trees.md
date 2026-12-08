# Weight and centroid recursions for 3D trees

This page concerns how the weight and the centroid of a rooted 3D tree are obtained from those of the subtrees that hang below the children of the root. It also concerns how the same quantities are obtained at the points that subdivide an edge. These are the quantities from which the node imbalance statistics of the tree are computed.

**Setting.** A *rooted 3D tree* $\mathsf{T}=((V,E),w)$ is a rooted tree with root $\rho$ whose vertices are distinct points of $\mathbb{R}^3$ (edges are straight segments) and whose edges carry weights $w(e)>0$ (e.g. volume); $w(\mathsf{T})=\sum_ew(e)$ is its weight. The *centroid* $\mathcal{C}(\mathsf{T})$ is the $w$-weighted mean of the edge midpoints, $\mathcal{C}(\mathsf{T})=\frac{1}{w(\mathsf{T})}\sum_{(u,v)\in E}w((u,v))\,\frac{u+v}{2}$. For a vertex $v$, $\mathsf{T}_v$ is the pending subtree (the subtree rooted at $v$ formed by $v$ and all its descendants) and $p(v)$ is the parent; when $v$ is a leaf, $w(\mathsf{T}_v)=0$ and $\mathcal{C}(\mathsf{T}_v)=v$. For the children $v_j$ of $\rho$, $e_j=(\rho,v_j)$ is the edge to $v_j$ and $\mathsf{T}_j=\mathsf{T}_{v_j}$. An *edge subdivision* of the edge $(p(v),v)$ at the point $s_x=v+(p(v)-v)x$ with $x\in(0,1)$ replaces this edge by the edges $(p(v),s_x)$ and $(s_x,v)$ with weights $w((p(v),v))(1-x)$ and $w((p(v),v))x$; all other vertices, edges and weights stay unchanged.

**Proposition.** Weights and centroids satisfy $w(\mathsf{T})=\sum_j\big(w(e_j)+w(\mathsf{T}_j)\big)$ and $\mathcal{C}(\mathsf{T})=\frac{1}{w(\mathsf{T})}\sum_j\big(w(e_j)\tfrac{\rho+v_j}{2}+w(\mathsf{T}_j)\mathcal{C}(\mathsf{T}_j)\big)$ over the children $v_j$ of $\rho$, with closed forms for the weight and the centroid of the pending subtree $\mathsf{T}_{s_x}$ at every subdivision point $s_x$ of an edge.

## Sources

- Sophie J. Kersting, A. Luise Kühn and Mareike Fischer, "Measuring 3D tree imbalance of plant models using graph-theoretical approaches", Ecological Informatics 80 (2024), 102438, <https://doi.org/10.1016/j.ecoinf.2023.102438>; numbering as in arXiv:2307.14537: Proposition 4.8 and Corollary 4.9.

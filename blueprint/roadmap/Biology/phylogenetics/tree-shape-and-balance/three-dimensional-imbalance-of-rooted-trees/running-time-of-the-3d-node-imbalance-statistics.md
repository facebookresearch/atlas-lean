# Running time of the 3D node imbalance statistics

This page concerns the cost of computing the centroid-based node imbalance statistics at all non-root vertices of a rooted 3D tree, measured in the numbers of leaves and interior nodes of the tree.

**Setting.** A *rooted 3D tree* $\mathsf{T}=((V,E),w)$ is a rooted tree with root $\rho$ whose vertices are distinct points of $\mathbb{R}^3$ (edges are straight segments) and whose edges carry weights $w(e)>0$ (e.g. volume); $w(\mathsf{T})=\sum_ew(e)$. The tree has $n$ leaves and $m$ interior nodes (vertices that are not leaves), so $|V|=n+m$. The *centroid* $\mathcal{C}(\mathsf{T})$ is the $w$-weighted mean of the edge midpoints, $\mathcal{C}(\mathsf{T})=\frac{1}{w(\mathsf{T})}\sum_{(u,v)\in E}w((u,v))\,\frac{u+v}{2}$. For a vertex $v$, $\mathsf{T}_v$ is the pending subtree (the subtree rooted at $v$ formed by $v$ and all its descendants), with $\mathcal{C}(\mathsf{T}_v)=v$ when $v$ is a leaf, and $p(v)$ is the parent; for $v\neq\rho$, $e_v=(p(v),v)$ is the incoming edge of $v$. The weights and centroids of pending subtrees are obtained recursively from those of the children of a vertex, as on [Weight and centroid recursions for 3D trees](weight-and-centroid-recursions-for-3d-trees.md).

**Node imbalance statistics** (with respect to the incoming edge $e_v=(p(v),v)$ of $v\neq\rho$, all equal to $0$ if $\mathcal{C}(\mathsf{T}_v)=v$, e.g. at leaves), where $\angle(a,b)\in[0,\pi]$ is the angle between two vectors $a,b$ and $d$ is the Euclidean distance:

- centroid angle $\mathcal{A}(v)=\angle\big(\mathcal{C}(\mathsf{T}_v)-v,\ v-p(v)\big)\in[0,\pi]$;
- minimal centroid angle $\alpha(v)=\min\{\mathcal{A}(v),\pi-\mathcal{A}(v)\}\in[0,\pi/2]$;
- relative centroid distance $\mu(v)=d\big(\mathcal{C}(\mathsf{T}_v),g_{v,p(v)}\big)/d\big(\mathcal{C}(\mathsf{T}_v),v\big)\in[0,1]$, with $g_{v,p(v)}$ the line through $v$ and $p(v)$ (so $\mu=\sin\alpha$);
- expanded relative centroid distance $\mathcal{M}(v)=\mu(v)$ if $\mathcal{A}(v)\le\pi/2$ and $2-\mu(v)$ otherwise, in $[0,2]$.

The *node statistics* of $\mathsf{T}$ are the values $\mathcal{A}(v),\alpha(v),\mathcal{M}(v),\mu(v)$ at all vertices $v\neq\rho$.

**Proposition.** Using these recursions, all node statistics are computable in $O(m+n)$ time for a tree with $n$ leaves and $m$ interior nodes.

## Sources

- Sophie J. Kersting, A. Luise Kühn and Mareike Fischer, "Measuring 3D tree imbalance of plant models using graph-theoretical approaches", Ecological Informatics 80 (2024), 102438, <https://doi.org/10.1016/j.ecoinf.2023.102438>; numbering as in arXiv:2307.14537: Proposition 4.10.

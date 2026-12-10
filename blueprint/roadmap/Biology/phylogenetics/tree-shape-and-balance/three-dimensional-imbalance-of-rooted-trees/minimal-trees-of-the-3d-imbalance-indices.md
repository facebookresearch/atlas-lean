# Minimal trees of the 3D imbalance indices

This page concerns which rooted 3D trees attain the minimal value $0$ of a centroid-based 3D imbalance index. It also asks whether this can be decided from the finitely many node imbalance values at the vertices, without integrating along edges.

**Setting.** A *rooted 3D tree* $\mathsf{T}=((V,E),w)$ is a rooted tree with root $\rho$ whose vertices are distinct points of $\mathbb{R}^3$ (edges are straight segments) and whose edges carry weights $w(e)>0$ (e.g. volume); $\ell(e)$ is the edge length, $w(\mathsf{T})=\sum_ew(e)$ and $\ell(\mathsf{T})=\sum_e\ell(e)$. A vertex is *interior* when it is not a leaf. The *centroid* $\mathcal{C}(\mathsf{T})$ is the $w$-weighted mean of the edge midpoints, $\mathcal{C}(\mathsf{T})=\frac{1}{w(\mathsf{T})}\sum_{(u,v)\in E}w((u,v))\,\frac{u+v}{2}$. For a vertex $v$, $\mathsf{T}_v$ is the pending subtree (the subtree rooted at $v$ formed by $v$ and all its descendants), with $\mathcal{C}(\mathsf{T}_v)=v$ when $v$ is a leaf, and $p(v)$ is the parent; for $v\neq\rho$, $e_v=(p(v),v)$ is the incoming edge of $v$.

**Node imbalance statistics** (with respect to the incoming edge $e_v=(p(v),v)$ of $v\neq\rho$, all equal to $0$ if $\mathcal{C}(\mathsf{T}_v)=v$, e.g. at leaves), where $\angle(a,b)\in[0,\pi]$ is the angle between two vectors $a,b$ and $d$ is the Euclidean distance:

- centroid angle $\mathcal{A}(v)=\angle\big(\mathcal{C}(\mathsf{T}_v)-v,\ v-p(v)\big)\in[0,\pi]$;
- minimal centroid angle $\alpha(v)=\min\{\mathcal{A}(v),\pi-\mathcal{A}(v)\}\in[0,\pi/2]$;
- relative centroid distance $\mu(v)=d\big(\mathcal{C}(\mathsf{T}_v),g_{v,p(v)}\big)/d\big(\mathcal{C}(\mathsf{T}_v),v\big)\in[0,1]$, with $g_{v,p(v)}$ the line through $v$ and $p(v)$ (so $\mu=\sin\alpha$);
- expanded relative centroid distance $\mathcal{M}(v)=\mu(v)$ if $\mathcal{A}(v)\le\pi/2$ and $2-\mu(v)$ otherwise, in $[0,2]$.

**Indices.** For $i\in\{\mathcal{A},\alpha,\mathcal{M},\mu\}$ and $x\in(0,1)$, $i_{\mathsf{T},e_v}(s_x)$ is the value of $i$ at the point $s_x=v+(p(v)-v)x$ in the tree obtained by subdividing $e_v$ at $s_x$ (replacing $e_v$ by the edges $(p(v),s_x)$ and $(s_x,v)$ with weights $w(e_v)(1-x)$ and $w(e_v)x$), computed from $s_x$, the line of $e_v$ and the centroid of the subtree pending at $s_x$; for $x=0$, $s_0=v$ and $i_{\mathsf{T},e_v}(v)=i(v)$. The *edge imbalance* is the average of $i$ over all subdivision points of the edge, $i_{\mathsf{T}}(e_v)=\int_0^1 i_{\mathsf{T},e_v}\big(v+(p(v)-v)x\big)\,dx$. The 3D imbalance indices derived from $i$ are $\widetilde{I}^{w}(\mathsf{T})=\frac{1}{w(\mathsf{T})}\sum_{v\in V\setminus\{\rho\}}w(e_v)\,i_{\mathsf{T}}(e_v)$ and $\widetilde{I}^{\ell}(\mathsf{T})=\frac{1}{\ell(\mathsf{T})}\sum_{v\in V\setminus\{\rho\}}\ell(e_v)\,i_{\mathsf{T}}(e_v)$ (both $0$ if $|V|=1$), the means of the edge imbalances weighted by $w(e)$ and by $\ell(e)$ respectively.

**Theorem.** For each $i$, $\widetilde{I}^{w}(\mathsf{T})=0\iff\widetilde{I}^{\ell}(\mathsf{T})=0\iff i(v)=0$ for every interior non-root vertex $v$: for $\alpha,\mu$ this means every subtree centroid lies on the line of its incoming edge, and for $\mathcal{A},\mathcal{M}$ that it lies on that line ahead of $v$ in the growth direction ($\mathcal{C}(\mathsf{T}_v)=v+x(v-p(v))$ with $x>0$) or equals $v$.

## Expansion

Minimality follows because each edge integral is continuous and non-negative and vanishes only when it vanishes at the edge's lower endpoint.

## Sources

- Sophie J. Kersting, A. Luise Kühn and Mareike Fischer, "Measuring 3D tree imbalance of plant models using graph-theoretical approaches", Ecological Informatics 80 (2024), 102438, <https://doi.org/10.1016/j.ecoinf.2023.102438>; numbering as in arXiv:2307.14537: Theorem 4.12.

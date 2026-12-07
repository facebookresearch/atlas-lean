# Fermat–Weber set is the central covector cell

This page locates the set of minimizers of the summed asymmetric tropical distance to finitely many sites in the tropical projective torus. It says which cell of the polyhedral subdivision induced by the sites this set is, and what kind of polyhedron it is.

**Setting.** On the tropical projective torus $\mathbb R^n/\mathbb R\mathbf 1$, where $\mathbf 1$ is the all-ones vector and $[n]=\{1,\dots,n\}$, the *asymmetric tropical distance* is

$$d_\triangle(a,b)=\sum_{i\in[n]}(b_i-a_i)-n\min_{i\in[n]}(b_i-a_i)=\sum_{i}(b_i-a_i)+n\max_i(a_i-b_i),$$

which is well defined modulo $\mathbb R\mathbf 1$, non-negative, and in general not symmetric. For sites $V=\{v_1,\dots,v_m\}$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{i}d_\triangle(v_i,x)$. Identify the torus with the hyperplane $\mathcal H=\{x\in\mathbb R^n:x_1+\dots+x_n=0\}$, which contains exactly one representative of each point, as the source does. With $x$ and all sites represented in $\mathcal H$, and $v_{ij}$ the $j$-th coordinate of $v_i$, this sum equals $n\sum_i\max_j(v_{ij}-x_j)$.

The *max-tropical convex hull* of $V$ is $\{(\max_i(\lambda_i+v_{i1}),\dots,\max_i(\lambda_i+v_{in})):\lambda\in\mathbb R^m\}+\mathbb R\mathbf 1$. For each site $v_i$, the function $x\mapsto d_\triangle(v_i,x)$ is linear on each of the $n$ closed sectors $\{x\in\mathcal H:v_{ij}-x_j=\max_k(v_{ik}-x_k)\}$, $j\in[n]$, of the min-tropical hyperplane with apex $v_i$. The *covector decomposition* induced by $V$ is the polyhedral subdivision of $\mathcal H$ formed by the common refinement of these sectors over all sites. It is dual to the regular subdivision $\Sigma(V)$ of $\Delta_{m-1}\times\Delta_{n-1}=\mathrm{conv}\{(e_i,e_j):i\in[m],\,j\in[n]\}$ obtained by lifting $(e_i,e_j)$ to height $v_{ij}$ and taking upper faces. Its *central cell* is the cell dual to the unique cell of $\Sigma(V)$ that contains the barycenter $(\tfrac1m\mathbf 1,\tfrac1n\mathbf 1)$ in its relative interior. A *polytrope* is a polyhedron in $\mathcal H$ that is convex in the ordinary sense and both max- and min-tropically convex.

**Theorem.** $\mathrm{FW}(V)$ is the central cell of the covector decomposition induced by $V$. It is a bounded polytrope, convex both classically and tropically, and it lies in the max-tropical convex hull of $V$.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Theorem 4, Section 3, <https://doi.org/10.48550/arXiv.2205.00036>.

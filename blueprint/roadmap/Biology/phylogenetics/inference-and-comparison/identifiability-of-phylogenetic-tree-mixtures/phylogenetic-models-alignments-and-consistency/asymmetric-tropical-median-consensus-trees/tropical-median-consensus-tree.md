# Tropical median consensus tree

This page defines a consensus method. The method turns several equidistant phylogenetic trees on the same leaves into one tree, and it uses the minimizers of the summed asymmetric tropical distance to the input trees.

**Setting.** A rooted metric tree with $n$ labeled leaves is *equidistant* if every leaf has the same distance to the root. Its distance vector $D=(d_{ij})\in\mathbb R^{\binom n2}$ lists the distances $d_{ij}$ between leaves $i<j$, and these vectors are exactly the ultrametrics. Let $N=\binom n2$ and let $\mathbf 1$ be the all-ones vector. The *space of equidistant trees* $\mathcal T_n$ is the set of these vectors modulo $\mathbb R\mathbf 1$, which is a subset of the tropical projective torus $\mathbb R^{N}/\mathbb R\mathbf 1$. On this torus, the *asymmetric tropical distance* is $d_\triangle(a,b)=\sum_{p\in[N]}(b_p-a_p)+N\max_{p\in[N]}(a_p-b_p)$, where $[N]=\{1,\dots,N\}$. For $V=\{D_1,\dots,D_m\}\subset\mathcal T_n$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{\ell}d_\triangle(D_\ell,x)$.

For distinct $p,q\in[N]$, let $a_{pq}=\max\{x_p-x_q:x\in\mathrm{FW}(V)\}$, and let $a_{pp}=0$. The *tropical vertices* of $\mathrm{FW}(V)$ are the points $A_p=(-a_{p1},\dots,-a_{pN})$ for $p\in[N]$. The *max-tropical convex hull* of $V$ is $\{(\max_\ell(\lambda_\ell+D_{\ell,1}),\dots,\max_\ell(\lambda_\ell+D_{\ell,N})):\lambda\in\mathbb R^m\}+\mathbb R\mathbf 1$, where $D_{\ell,p}$ is the $p$-th coordinate of $D_\ell$.

**Definition.** Let $V$ be a set of $m$ equidistant trees on $n$ leaves. The *tropical median consensus tree* of $V$ is the ordinary average of the tropical vertices of $\mathrm{FW}(V)$; it lies in $\mathrm{FW}(V)$, which is classically convex, and hence in the max-tropical convex hull of $V$.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Definition 20, Section 5, <https://doi.org/10.48550/arXiv.2205.00036>.

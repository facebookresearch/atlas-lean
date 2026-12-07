# Fermat–Weber trees share one topology

This page asks what the minimizers of the summed asymmetric tropical distance look like when the sites are equidistant phylogenetic trees. It asks whether the minimizers are again trees, and how their shapes compare.

**Setting.** A rooted metric tree with $n$ labeled leaves is *equidistant* if every leaf has the same distance to the root. Its distance vector $D=(d_{ij})\in\mathbb R^{\binom n2}$ lists the distances $d_{ij}$ between leaves $i<j$, and these vectors are exactly the ultrametrics. Let $N=\binom n2$ and let $\mathbf 1$ be the all-ones vector. The *space of equidistant trees* $\mathcal T_n$ is the set of these vectors modulo $\mathbb R\mathbf 1$, which is a subset of the tropical projective torus $\mathbb R^{N}/\mathbb R\mathbf 1$. It is the Bergman fan of the graphic matroid of $K_n$ modulo $\mathbb R\mathbf 1$. On this torus, the *asymmetric tropical distance* is $d_\triangle(a,b)=\sum_{p\in[N]}(b_p-a_p)+N\max_{p\in[N]}(a_p-b_p)$, where $[N]=\{1,\dots,N\}$. For $V=\{D_1,\dots,D_m\}\subset\mathcal T_n$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{\ell}d_\triangle(D_\ell,x)$. The *topology* of an equidistant tree is its underlying rooted tree with labeled leaves, with edge lengths ignored.

**Theorem.** Let $V$ be a set of $m$ equidistant (ultrametric) trees on $n$ leaves, viewed in $\mathbb R^{\binom n2}$ through their distance vectors. Then $\mathrm{FW}(V)$ consists of equidistant trees that all share one topology.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Theorem 18, Section 5, <https://doi.org/10.48550/arXiv.2205.00036>.

# Dimension bound for Fermat–Weber sets of trees

When the sites are finitely many equidistant phylogenetic trees on the same leaves, this page asks how large the set of minimizers of the summed asymmetric tropical distance to them can be, measured by its dimension, in terms of the number of trees and the number of leaves.

**Setting.** A rooted metric tree with $n$ labeled leaves is *equidistant* if every leaf has the same distance to the root. Its distance vector $D=(d_{ij})\in\mathbb R^{\binom n2}$ lists the distances $d_{ij}$ between leaves $i<j$, and these vectors are exactly the ultrametrics. Let $N=\binom n2$, let $[N]=\{1,\dots,N\}$ and let $\mathbf 1$ be the all-ones vector of length $N$. The *space of equidistant trees* $\mathcal T_n$ is the set of these vectors modulo $\mathbb R\mathbf 1$, which is a subset of the tropical projective torus $\mathbb R^{N}/\mathbb R\mathbf 1$. Identify this torus with the hyperplane $\mathcal H=\{x\in\mathbb R^N:x_1+\dots+x_N=0\}$, which contains exactly one representative of each point, as the source does. On this torus, the *asymmetric tropical distance* is $d_\triangle(a,b)=\sum_{p\in[N]}(b_p-a_p)+N\max_{p\in[N]}(a_p-b_p)$, which does not depend on the chosen representatives of $a$ and $b$. For a set $V=\{D_1,\dots,D_m\}\subset\mathcal T_n$ of $m$ equidistant trees, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of points $x\in\mathcal H$ that minimize $x\mapsto\sum_{\ell=1}^m d_\triangle(D_\ell,x)$. Here $\dim\mathrm{FW}(V)$ is the dimension of the affine hull of $\mathrm{FW}(V)$ in $\mathcal H$, $\gcd(m,N)$ is the greatest common divisor of $m$ and $N$, and $\min$ takes the smaller of two numbers.

**Theorem.** Let $V$ be a set of $m$ equidistant (ultrametric) trees on $n$ leaves, viewed in $\mathbb R^{\binom n2}$ through their distance vectors. Then $\dim\mathrm{FW}(V)\le\min\big(n-1,\gcd(m,\binom n2)\big)-1$.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Corollary 19, Section 5, <https://doi.org/10.48550/arXiv.2205.00036>.

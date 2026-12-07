# Fermat–Weber sets in strongly polynomial time

This page is about computing an explicit description of the whole set of minimizers of the summed asymmetric tropical distance to finitely many sites, given by its ordinary facets and by its tropical vertices.

**Setting.** On the tropical projective torus $\mathbb R^n/\mathbb R\mathbf 1$, where $\mathbf 1$ is the all-ones vector and $[n]=\{1,\dots,n\}$, the *asymmetric tropical distance* is

$$d_\triangle(a,b)=\sum_{i\in[n]}(b_i-a_i)-n\min_{i\in[n]}(b_i-a_i)=\sum_{i}(b_i-a_i)+n\max_i(a_i-b_i),$$

which is well defined modulo $\mathbb R\mathbf 1$, non-negative, and in general not symmetric. For sites $V=\{v_1,\dots,v_m\}$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{i}d_\triangle(v_i,x)$. Identify the torus with the hyperplane $\mathcal H=\{x\in\mathbb R^n:x_1+\dots+x_n=0\}$, which contains exactly one representative of each point, as the source does.

The *facets* of $\mathrm{FW}(V)$ are its facets as an ordinary polytope in $\mathcal H$. For distinct $k,\ell\in[n]$, let $a_{k\ell}=\max\{x_k-x_\ell:x\in\mathrm{FW}(V)\}$, and let $a_{kk}=0$. The *tropical vertices* of $\mathrm{FW}(V)$ are the points $A_k=(-a_{k1},\dots,-a_{kn})$ for $k\in[n]$. An algorithm runs in *strongly polynomial time* if its number of arithmetic operations is bounded by a polynomial in $m$ and $n$ alone, and the numbers it handles stay of polynomial size.

**Theorem.** Given the sites $V$, the facets and tropical vertices of $\mathrm{FW}(V)$ can be found in strongly polynomial time.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Corollary 17, Section 4, <https://doi.org/10.48550/arXiv.2205.00036>.

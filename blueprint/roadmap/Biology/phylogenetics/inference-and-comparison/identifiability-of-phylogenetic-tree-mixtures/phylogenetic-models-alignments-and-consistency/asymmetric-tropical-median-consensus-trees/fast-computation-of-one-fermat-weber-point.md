# Fast computation of one Fermat–Weber point

This page is about the running time of computing a single minimizer of the summed asymmetric tropical distance to $m$ sites in the tropical projective torus with $n$ coordinates, when there are at least as many sites as coordinates.

**Setting.** On the tropical projective torus $\mathbb R^n/\mathbb R\mathbf 1$, where $\mathbf 1$ is the all-ones vector and $[n]=\{1,\dots,n\}$, the *asymmetric tropical distance* is

$$d_\triangle(a,b)=\sum_{i\in[n]}(b_i-a_i)-n\min_{i\in[n]}(b_i-a_i)=\sum_{i}(b_i-a_i)+n\max_i(a_i-b_i),$$

which is well defined modulo $\mathbb R\mathbf 1$, non-negative, and in general not symmetric. For $m$ sites $V=\{v_1,\dots,v_m\}$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{i}d_\triangle(v_i,x)$, and its points are the *Fermat–Weber points*. Identify the torus with the hyperplane $\mathcal H=\{x\in\mathbb R^n:x_1+\dots+x_n=0\}$, which contains exactly one representative of each point, as the source does. With $x$ and all sites represented in $\mathcal H$, and $v_{ij}$ the $j$-th coordinate of $v_i$, this sum equals $n\sum_i\max_j(v_{ij}-x_j)$.

**Theorem.** For $m\ge n$, one Fermat–Weber point can be computed in $O(n^2m\log^2m)$ time.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Corollary 16, Section 4, <https://doi.org/10.48550/arXiv.2205.00036>.

# Even splitting characterizes Fermat–Weber points

This page characterizes the minimizers of the summed asymmetric tropical distance to finitely many sites in the tropical projective torus. It uses a balancing condition on how the sites fall into the closed sectors around a point.

**Setting.** On the tropical projective torus $\mathbb R^n/\mathbb R\mathbf 1$, where $\mathbf 1$ is the all-ones vector and $[n]=\{1,\dots,n\}$, the *asymmetric tropical distance* is

$$d_\triangle(a,b)=\sum_{i\in[n]}(b_i-a_i)-n\min_{i\in[n]}(b_i-a_i)=\sum_{i}(b_i-a_i)+n\max_i(a_i-b_i),$$

which is well defined modulo $\mathbb R\mathbf 1$, non-negative, and in general not symmetric. For $m$ sites $V=\{v_1,\dots,v_m\}$, the *Fermat–Weber set* $\mathrm{FW}(V)$ is the set of minimizers of $x\mapsto\sum_{i}d_\triangle(v_i,x)$. Identify the torus with the hyperplane $\mathcal H=\{x\in\mathbb R^n:x_1+\dots+x_n=0\}$, which contains exactly one representative of each point, as the source does. With $x$ and all sites represented in $\mathcal H$, and $v_{ij}$ the $j$-th coordinate of $v_i$, this sum equals $n\sum_i\max_j(v_{ij}-x_j)$. So the Fermat–Weber problem is the linear program that minimizes $n(t_1+\dots+t_m)$ subject to $v_{ij}-x_j\le t_i$ for all $i\in[m]$ and $j\in[n]$ and $x_1+\dots+x_n=0$. Its linear programming dual is a transportation problem with supplies $n$ at the $m$ sites and demands $m$ at the $n$ coordinates.

For $J\subseteq[n]$ and $u\in\mathcal H$, let $S_J(u)=\{x\in\mathcal H:\max_{j\in J}(x_j-u_j)\ge\max_{i\notin J}(x_i-u_i)\}$, with $S_\emptyset(u)=\emptyset$ and $S_{[n]}(u)=\mathcal H$. For $j\in[n]$, the set $S_{\{j\}}(u)$ is the closed sector with apex $u$ indexed by $j$, and $S_J(u)$ is the union of the sectors $S_{\{j\}}(u)$ with $j\in J$. A point $u$ *evenly splits* $V$ if, for every $J\subseteq[n]$, the union $S_J(u)$ of the closed sectors with apex $u$ indexed by $J$ contains at least $m|J|/n$ sites.

**Theorem.** For every point $u\in\mathcal H$, $u\in\mathrm{FW}(V)$ iff $u$ evenly splits $V$.

## Sources

- Andrei Comăneci and Michael Joswig, "Tropical medians by transportation", *Mathematical Programming* 205 (2024), 813–839, <https://doi.org/10.1007/s10107-023-01996-8>. Preprint version: arXiv:2205.00036v2 (2023), Theorem 15, Section 4, <https://doi.org/10.48550/arXiv.2205.00036>.

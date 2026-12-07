# Projected-gradient optimality for circular NNLS

This page is about how iterative methods for the NeighborNet split-weight problem recognize an optimal solution. They use a projected gradient, which ignores the directions that the non-negativity constraints block.

**Setting.** Let $X$ be a set of $n$ taxa with an ordering $\theta = (x_1, \dots, x_n)$. A split $A|B$ is a bipartition of $X$ into non-empty parts; its split pseudometric is $\delta_{A|B}(i,j) = 1$ if $A|B$ separates $x_i$ and $x_j$ and $0$ otherwise. The splits compatible with $\theta$ are the $\binom n2$ interval splits $S_{pq} = \{x_p, \dots, x_q\} \mid X \setminus \{x_p, \dots, x_q\}$, $1 < p \le q \le n$. $A$ is the $\binom n2 \times \binom n2$ 0/1 matrix with $A_{(ij), S} = \delta_S(i,j)$, and $d = (d_{ij})_{i<j}$ is the vector of observed distances. The NNLS problem is to minimize $f(\lambda) = \tfrac12\|A\lambda - d\|_2^2$ over $\lambda \ge 0$ (entrywise). This has the same minimizer, the NNLS optimum, as $\|A\lambda - d\|_2^2$. Its gradient is $\nabla f(\lambda) = A^{\mathsf T}(A\lambda - d)$. For $\lambda \ge 0$ the projected gradient is

$$g_S = \begin{cases}\nabla f(\lambda)_S & \lambda_S > 0,\\ \min(\nabla f(\lambda)_S, 0) & \lambda_S = 0.\end{cases}$$

Iterative NNLS methods (active set, projected gradient, conjugate gradient variants) stop when $\|g\|_2 < \delta$ for a tolerance $\delta > 0$.

**Lemma.** For $\lambda \ge 0$, $g = 0$ characterizes the NNLS optimum: $g = 0$ if and only if $\lambda$ solves the NNLS problem.

## Expansion

The matrix is badly conditioned. Numerical estimates of its condition number $\kappa_2(A) = \|A\|_2\,\|A^{-1}\|_2$ for $n \le 50$ grow rapidly with $n$. So convergence thresholds must scale with $\|A^{\mathsf T}d\|_2$ rather than being fixed.

## Sources

- D. Bryant, D. H. Huson, "NeighborNet: improved algorithms and implementation", Frontiers in Bioinformatics 3:1178600 (2023), Section 4.2, <https://doi.org/10.3389/fbinf.2023.1178600>, PMCID PMC10548196.

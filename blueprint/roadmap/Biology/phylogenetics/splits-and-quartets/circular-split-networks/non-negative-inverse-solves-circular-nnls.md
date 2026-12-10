# Non-negative inverse solves circular NNLS

This page asks when one inversion of the split matrix solves the non-negative least-squares problem for the split weights of a circular ordering. In that case, no iterative optimization is needed.

**Setting.** Let $X$ be a set of $n$ taxa with an ordering $\theta = (x_1, \dots, x_n)$. A split $A|B$ is a bipartition of $X$ into non-empty parts; its split pseudometric is $\delta_{A|B}(i,j) = 1$ if $A|B$ separates $x_i$ and $x_j$ and $0$ otherwise. The splits compatible with $\theta$ are the $\binom n2$ interval splits $S_{pq} = \{x_p, \dots, x_q\} \mid X \setminus \{x_p, \dots, x_q\}$, $1 < p \le q \le n$. $A$ is the $\binom n2 \times \binom n2$ 0/1 matrix with $A_{(ij), S} = \delta_S(i,j)$. It is square and invertible, and $A^{-1}$ is its inverse. The observed distances form a vector $d = (d_{ij})_{i<j}$ indexed by pairs of taxa. The NNLS problem is to minimize $\|A\lambda - d\|_2^2$ over weight vectors $\lambda \ge 0$, and its minimizer is the NNLS optimum. An inequality $v \ge 0$ between vectors holds entrywise.

**Proposition.** If $A^{-1}d \ge 0$ then $\lambda = A^{-1}d$ is the NNLS optimum and is obtained in $O(n^2)$ time.

## Sources

- D. Bryant, D. H. Huson, "NeighborNet: improved algorithms and implementation", Frontiers in Bioinformatics 3:1178600 (2023), Section 4.2, <https://doi.org/10.3389/fbinf.2023.1178600>, PMCID PMC10548196.

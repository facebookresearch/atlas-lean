# Optimal value of the cut-covering linear relaxation

Let $V$ be a set, let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps. They give an undirected multigraph on $V$ in which the edge $e$ joins $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$; loops and parallel edges are allowed. For a finite set $S \subseteq V$, the [cut](../../../../GraphTheory/graph-families-and-operations/finite-multigraphs/cut.md) $\delta(S)$ is the set of edges with exactly one endpoint in $S$, so it contains no loop.

Let $c : E \to \mathbb{R}$ be costs of any sign, let $u : E \to \mathbb{Z}$ be integer capacities and let the requirement $f$ assign an integer $f(S)$ to each finite set $S \subseteq V$. The cut-covering linear relaxation of the survivable network design problem is the linear program

$$
\min \; \sum_{e \in E} c_e x_e \quad \text{subject to} \quad \sum_{e \in \delta(S)} x_e \ge f(S) \; (\text{finite } S \subseteq V), \quad 0 \le x_e \le u_e \; (e \in E)
$$

over real vectors $x \in \mathbb{R}^E$. Its *optimal value* is the infimum, in the extended reals, of $\sum_{e \in E} c_e x_e$ over all its [solutions](is-lp-solution.md) $x$. It is $+\infty$ when there is no solution.

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, <https://doi.org/10.1007/s004930170004>, §2 (not read; unverified)
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, <https://doi.org/10.1017/CBO9780511977152>, §10.1.1, for $0 \le x_e \le 1$ (not read; unverified)
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, the linear program (11.17) (p. 298), for costs $c_e \ge 0$ and $0 \le x_e \le 1$ (not read; unverified)

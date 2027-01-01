# Solutions of the cut-covering linear relaxation

Let $V$ be a set, let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps. They give an undirected multigraph on $V$ in which the edge $e$ joins $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$; loops and parallel edges are allowed. For a finite set $S \subseteq V$, the [cut](../../../../GraphTheory/graph-families-and-operations/finite-multigraphs/cut.md) $\delta(S)$ is the set of edges with exactly one endpoint in $S$, so it contains no loop.

Let $u : E \to \mathbb{Z}$ be integer capacities and let the requirement $f$ assign an integer $f(S)$ to each finite set $S \subseteq V$. A *solution* of the cut-covering linear program is a real vector $x \in \mathbb{R}^E$ such that

- $0 \le x_e \le u_e$ for every edge $e \in E$, and
- $\sum_{e \in \delta(S)} x_e \ge f(S)$ for every finite set $S \subseteq V$.

These are the constraints of the [survivable network design problem](is-solution.md) without integrality.

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, <https://doi.org/10.1007/s004930170004>, §2 (not read; unverified)
- L. C. Lau, R. Ravi, and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, <https://doi.org/10.1017/CBO9780511977152>, §10.1.1, for $0 \le x_e \le 1$ (not read; unverified)
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, the linear program (11.17) (p. 298), for $0 \le x_e \le 1$ (not read; unverified)

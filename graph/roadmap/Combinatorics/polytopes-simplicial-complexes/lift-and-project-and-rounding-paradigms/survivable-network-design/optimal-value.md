# Optimal value of the survivable network design problem

Let $V$ be a set, let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps. They give an undirected multigraph on $V$ in which the edge $e$ joins $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$; loops and parallel edges are allowed. For a finite set $S \subseteq V$, the [cut](../../../../GraphTheory/graph-families-and-operations/finite-multigraphs/cut.md) $\delta(S)$ is the set of edges with exactly one endpoint in $S$, so it contains no loop.

Let $c : E \to \mathbb{R}$ be costs of any sign, let $u : E \to \mathbb{Z}$ be integer capacities and let the requirement $f$ assign an integer $f(S)$ to each finite set $S \subseteq V$. The survivable network design problem asks for a [solution](is-solution.md) of least cost, that is, for an integer vector $x \in \mathbb{Z}^E$ minimising $\sum_{e \in E} c_e x_e$ subject to $0 \le x_e \le u_e$ for every edge $e$ and $\sum_{e \in \delta(S)} x_e \ge f(S)$ for every finite $S \subseteq V$.

Its *optimal value* is the infimum, in the extended reals, of $\sum_{e \in E} c_e x_e$ over all solutions $x$. It is $+\infty$ when there is no solution.

## Sources

- K. Jain, "A factor 2 approximation algorithm for the generalized Steiner network problem", *Combinatorica* 21(1) (2001), 39–60, <https://doi.org/10.1007/s004930170004>, §2 (not read; unverified)
- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3, the integer program (p. 297), for costs $c_e \ge 0$, $x_e \in \{0, 1\}$ and the requirement $f(S) = \max_{i \in S,\, j \notin S} r_{ij}$ (not read; unverified)

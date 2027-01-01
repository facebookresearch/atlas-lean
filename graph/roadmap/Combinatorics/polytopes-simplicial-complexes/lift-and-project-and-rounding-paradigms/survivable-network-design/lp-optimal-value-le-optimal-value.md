# The cut-covering relaxation bounds the survivable network design optimum

Let $V$ be a set, let $E$ be a finite set and let $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps. They give an undirected multigraph on $V$ in which the edge $e$ joins $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$; loops and parallel edges are allowed. For a finite set $S \subseteq V$, the [cut](../../../../GraphTheory/graph-families-and-operations/finite-multigraphs/cut.md) $\delta(S)$ is the set of edges with exactly one endpoint in $S$, so it contains no loop.

Let $c : E \to \mathbb{R}$ be costs of any sign, let $u : E \to \mathbb{Z}$ be integer capacities and let the requirement $f$ assign an integer $f(S)$ to each finite set $S \subseteq V$. Then the [optimal value of the cut-covering linear relaxation](lp-optimal-value.md) is at most the [optimal value of the survivable network design problem](optimal-value.md):

$$
\inf_{x \in \mathbb{R}^E} \sum_{e \in E} c_e x_e \;\le\; \inf_{x \in \mathbb{Z}^E} \sum_{e \in E} c_e x_e,
$$

where both infima are taken in the extended reals over the vectors with $0 \le x_e \le u_e$ for every edge $e$ and $\sum_{e \in \delta(S)} x_e \ge f(S)$ for every finite $S \subseteq V$. An infimum over no vectors is $+\infty$.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website, <https://www.designofapproxalgs.com/book.pdf>, §11.3 (p. 297), which calls the linear program the relaxation of the integer program (not read; unverified)

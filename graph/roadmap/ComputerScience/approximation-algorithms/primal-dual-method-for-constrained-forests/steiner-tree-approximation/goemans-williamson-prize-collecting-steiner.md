# Goemans–Williamson 2-approximation for prize-collecting Steiner tree

Goemans and Williamson's primal-dual method grows dual variables on active components and, for the prize-collecting variants, lets a component deactivate once its dual growth has paid for the penalties of its vertices. This gives 2-approximations for the prize-collecting Steiner tree and traveling salesman problems.

**Theorem (Goemans and Williamson, 1995).** *(Prize-collecting Steiner tree.)* Let $G = (V, E)$ be a finite connected undirected graph with $n = |V| \ge 2$, edge costs $c \colon E \to \mathbb{R}_{\ge 0}$, vertex penalties $\pi \colon V \to \mathbb{R}_{\ge 0}$ and a root $r \in V$. For a subtree $T$ of $G$ containing $r$ (possibly the single vertex $r$) let

$$
\mathrm{cost}(T) = \sum_{e \in E(T)} c(e) + \sum_{v \in V \setminus V(T)} \pi(v),
$$

and let $\mathrm{OPT}$ be the minimum of $\mathrm{cost}(T)$. There is a deterministic polynomial-time algorithm that outputs a subtree $T$ containing $r$ with $\mathrm{cost}(T) \le 2\,\mathrm{OPT}$.

*(Prize-collecting TSP.)* Suppose moreover that $c$ is a metric on $V$ (on the complete graph). A *tour* is a closed walk starting and ending at $r$ that visits each of its vertices; it consists of $r$ alone (cost $0$), of $r$ and one other vertex $v$ traversed as $r, v, r$ (cost $2c(r, v)$), or of a cycle through $r$ and at least two other vertices. Its cost is its edge cost plus the penalties of the vertices it does not visit. There is a deterministic polynomial-time algorithm that outputs a tour of cost at most twice the minimum cost of a tour.

## Expansion

For the tree problem the algorithm is the general primal–dual scheme for constrained forest problems applied to the LP relaxation with variables $x_e$ for edges and $z_X$ for sets $X \subseteq V \setminus \{r\}$ of vertices left unconnected: minimize $\sum_e c_e x_e + \sum_X \pi(X) z_X$ subject to $x(\delta(S)) + \sum_{X \supseteq S} z_X \ge 1$ for every nonempty $S \subseteq V \setminus \{r\}$. Duals of all active components are raised uniformly; an edge becomes tight and merges components, and a component $S$ not containing $r$ becomes inactive when its total dual equals $\pi(S)$. At the end, edges are pruned: any subtree whose vertices were all deactivated together is deleted, its penalties being paid by the dual. The degree argument, that the average degree of active components in the final forest is less than $2$, gives $c(T) + 2\pi(V \setminus V(T)) \le 2 \sum_S y_S$, hence $\mathrm{cost}(T) \le 2\,\mathrm{LP} \le 2\,\mathrm{OPT}$.

Doubling the tree does not prove the tour bound, since it doubles edge costs but not penalties. Instead, the tour LP has the constraints $x(\delta(S)) + 2\sum_{X \supseteq S} z_X \ge 2$ for every nonempty $S \subseteq V \setminus \{r\}$ with penalty cost $\sum_X \pi(X) z_X$, and every tour gives a feasible solution. Halving a tour-LP solution gives a feasible solution of the tree LP with penalties $\pi/2$, so $\mathrm{LP}_{\mathrm{tree}}(c, \pi/2) \le \frac12 \mathrm{LP}_{\mathrm{tour}}(c, \pi)$. Running the tree algorithm with penalties $\pi/2$ yields $T$ with $c(T) + 2 \cdot \tfrac12 \pi(V \setminus V(T)) \le 2\,\mathrm{LP}_{\mathrm{tree}}(c, \pi/2)$; doubling and shortcutting $T$ (triangle inequality) gives a tour of cost at most $2c(T) + \pi(V \setminus V(T)) \le 4\,\mathrm{LP}_{\mathrm{tree}}(c, \pi/2) \le 2\,\mathrm{LP}_{\mathrm{tour}}(c, \pi)$, which is at most twice the optimal tour cost.

Key unstated prerequisites needed before this node is ready for formalization:

- The prize-collecting Steiner tree LP and the prize-collecting tour LP, their duals and weak duality.
- Primal–dual growth with component deactivation when the dual of a component reaches its total penalty, and the pruning rule.
- The averaging (degree) lemma giving the bound $c(T) + 2\pi(V \setminus V(T)) \le 2\sum_S y_S$.
- Doubling and shortcutting under the triangle inequality, and the comparison of the tree LP with halved penalties and the tour LP.

## Depends on

None.

## Proof depends on

- [Goemans–Williamson integrality gap for proper constrained forest problems](../exists-forest-cost-le-of-lp-feasible.md)

## Sources

- M. X. Goemans and D. P. Williamson, "A general approximation technique for constrained forest problems", SIAM Journal on Computing 24(2) (1995), 296–317, [https://doi.org/10.1137/s0097539793242618](https://doi.org/10.1137/s0097539793242618) (the prize-collecting Steiner tree and prize-collecting traveling salesman results with factor $2$, stated in Section 1 and proved in the section on prize-collecting problems, where the tour algorithm runs the tree algorithm with penalties halved).

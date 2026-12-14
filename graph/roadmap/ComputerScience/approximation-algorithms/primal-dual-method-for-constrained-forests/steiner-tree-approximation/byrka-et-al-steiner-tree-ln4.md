# Byrka–Grandoni–Rothvoß–Sanità ln 4 + ε Steiner tree approximation

Byrka, Grandoni, Rothvoß and Sanità solve an LP over directed components, sample one component with probability proportional to its LP value, contract it, and repeat. This iterative randomized rounding, which can be derandomized, gives a $(\ln 4 + \varepsilon)$-approximation for Steiner tree in graphs, below $1.39$.

**Theorem (Byrka, Grandoni, Rothvoß and Sanità, 2013).** Let $G = (V, E)$ be a finite connected undirected graph with edge costs $c \colon E \to \mathbb{R}_{\ge 0}$ and let $R \subseteq V$ be a nonempty set of terminals. A *Steiner tree* is a subtree of $G$ containing every vertex of $R$, of cost $c(T) = \sum_{e \in T} c(e)$, and $\mathrm{OPT}$ is the minimum cost of a Steiner tree. For every fixed $\varepsilon > 0$ there is a deterministic polynomial-time algorithm that outputs a Steiner tree of cost at most

$$
(\ln 4 + \varepsilon)\,\mathrm{OPT},
$$

and $\ln 4 + \varepsilon \lt 1.39$ for $0 \lt \varepsilon \le 0.0037$. Moreover, the integrality gap of the source's *directed-component cut relaxation* is at most $1.55$. In that relaxation one fixes a root $r \in R$ and works in the metric completion $d$ of $(G, c)$ (shortest-path distances); a *directed component* is a tree $K$ in the complete graph on $V$ with all arcs directed towards one terminal, its sink, whose leaves (its sources) are terminals, of cost $d(K)$ (the sum of $d$ over its arcs), and the relaxation minimizes $\sum_K d(K)\,x_K$ over $x \ge 0$ subject to $\sum \{x_K : K \text{ has a source in } U \text{ and its sink outside } U\} \ge 1$ for every nonempty $U \subseteq R \setminus \{r\}$.

## Expansion

Restricting to components with at most a constant number $k$ of terminals loses only a factor $1 + O(1/\log k)$ (Borchers–Du), so the relaxation can be solved in polynomial time. The algorithm repeatedly solves it, samples one component $K$ with probability $x_K/\sum_{K'} x_{K'}$, contracts its terminals into one terminal and continues until a single terminal remains. The analysis compares with a fixed optimal Steiner tree: a *witness tree* argument on the terminals shows that each optimal edge survives a number of iterations whose expectation is bounded, and a bridge lemma bounds how much of the optimal tree becomes redundant when a component is contracted; integrating the resulting differential inequality gives the factor $\ln 4$. Running the same analysis against the LP optimum instead of the integral optimum gives the integrality gap bound. Derandomization uses limited independence.

A formalization needs the $k$-restricted component theorem, the bridge (contraction) lemma, the witness-tree expectation bound and the final summation.

Key unstated prerequisites needed before this node is ready for formalization:

- Metric completion: replacing edge costs by shortest-path distances does not change the optimal Steiner tree cost, and a tree in the completion maps back to a connected subgraph of $G$ of no larger cost.
- Borchers–Du theorem: an optimal Steiner tree can be approximated within $1 + O(1/\log k)$ by a union of full components with at most $k$ terminals each.
- Bridge lemma: contracting a component reduces the cost of a minimum terminal spanning structure by at least the cost of the bridges it destroys.
- Witness-tree bound on the expected number of iterations an edge of the optimal tree remains needed.

## Depends on

- [Is Minimum Steiner Tree](../../metric-k-center-steiner-tree-and-tsp/is-minimum-steiner-tree.md)

## Proof depends on

- [Is Minimum Steiner Tree](../../metric-k-center-steiner-tree-and-tsp/is-minimum-steiner-tree.md)
- [The Kou-Markowsky-Berman heuristic for Steiner tree in graphs](../../metric-k-center-steiner-tree-and-tsp/kou-markowsky-berman-heuristic.md)

## Sources

- J. Byrka, F. Grandoni, T. Rothvoß and L. Sanità, "Steiner tree approximation via iterative randomized rounding", Journal of the ACM 60(1) (2013), Art. 6, 1–33, [https://doi.org/10.1145/2432622.2432628](https://doi.org/10.1145/2432622.2432628) (main results as stated in the abstract: cost at most $\ln(4) + \varepsilon \lt 1.39$ times optimal, derandomization by limited independence, and integrality gap of the LP at most $1.55$).

# Garg–Konjevod–Ravi polylogarithmic group Steiner tree

Garg, Konjevod and Ravi round an LP for group Steiner tree on a rooted tree by keeping each edge with probability equal to its LP value divided by that of its parent edge, repeating the rounding polylogarithmically many times. This gives an $O(\log k \log N)$-approximation on trees and a polylogarithmic one on general graphs.

**Theorem (Garg, Konjevod and Ravi, 2000).** Let $T$ be a finite tree rooted at $r$, with edge costs $c \colon E(T) \to \mathbb{R}_{\ge 0}$, and let $g_1, \dots, g_k \subseteq V(T)$ be $k \ge 2$ nonempty *groups* of vertices, with $N = \max_i |g_i| \ge 2$. The *group Steiner tree problem on trees* asks for a subtree containing $r$ and at least one vertex of every group, of minimum total edge cost $\mathrm{OPT}$. There are an absolute constant $C$ and a randomized polynomial-time algorithm that, with probability at least $1/2$, outputs such a subtree of cost at most

$$
C \log k \cdot \log N \cdot \mathrm{OPT}.
$$

Combined with a probabilistic approximation of the shortest-path metric of a general weighted graph by tree metrics (Bartal), the method gives a randomized polynomial-time algorithm with polylogarithmic approximation ratio for the group Steiner tree problem on general graphs.

## Expansion

Solve the LP relaxation on the tree: minimize $\sum_e c(e)\,x_e$ subject to each group receiving one unit of flow from the root along the tree, with $x_e$ at least the flow on $e$. In one round of rounding, each edge $e$ whose parent edge $f$ is selected (root edges are compared with $1$) is selected independently with probability $x_e/x_f$, so every edge is selected with probability exactly $x_e$ and the expected cost of a round is the LP value. Janson's inequality, applied to the correlated events that the selected edges contain a root path to a given vertex of a group, shows that, after a preprocessing of the fractional solution that makes the analysis depend on $\log N$ rather than on the depth of the tree, each group is reached in one round with probability $\Omega(1/\log N)$. Repeating the round $O(\log N \log k)$ times and taking the union reaches all groups with constant probability, while the expected cost is $O(\log N \log k)$ times the LP value; Markov's inequality finishes the argument. For general graphs, the instance is embedded into a random tree from Bartal's distribution with polylogarithmic expected distortion and the tree algorithm is applied there.

A formalization needs the tree LP and its flow formulation, the marginal-preserving dependent rounding, Janson's inequality with the variance computation, and the repetition/union bound argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Flow LP for group Steiner tree on a rooted tree and the fact that its value is at most $\mathrm{OPT}$.
- Dependent rounding on trees: selecting each edge with probability $x_e/x_{\mathrm{parent}(e)}$ given its parent yields marginals $x_e$.
- Janson's inequality, bounding the probability that none of a family of positively correlated monotone events occurs.
- Union bound over $k$ groups and Markov's inequality for the cost of $O(\log N \log k)$ rounds.
- Bartal's probabilistic approximation of finite metrics by dominating tree metrics with polylogarithmic expected distortion.

## Depends on

None.

## Proof depends on

None.

## Sources

- N. Garg, G. Konjevod and R. Ravi, "A polylogarithmic approximation algorithm for the group Steiner tree problem", Journal of Algorithms 37(1) (2000), 66–84, [https://doi.org/10.1006/jagm.2000.1096](https://doi.org/10.1006/jagm.2000.1096) (main results: randomized rounding on trees with ratio $O(\log k \log N)$ and the polylogarithmic ratio on general graphs, as stated in the title and introduction).

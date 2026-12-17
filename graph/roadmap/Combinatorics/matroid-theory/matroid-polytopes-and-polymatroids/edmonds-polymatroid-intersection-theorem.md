# Edmonds' polymatroid intersection theorem

The combined rank system for the intersection of two submodular polyhedra (or two polymatroids) on a common finite ground set is totally dual integral, yields the min-max equality equating $\max x(E)$ on $P(f_1) \cap P(f_2)$ with $\min_S (f_1(S) + f_2(E \setminus S))$, and has integral extreme points whenever both functions are integer-valued.

Let $E$ be a finite set, and let $f_1, f_2 : 2^E \to \mathbb{R}$ be two submodular functions with $f_1(\emptyset) = f_2(\emptyset) = 0$.

1. (**Total dual integrality of the intersection system**) The linear inequality system

$$
x(S) \le f_1(S) \; (S \subseteq E), \qquad x(S) \le f_2(S) \; (S \subseteq E)
$$

defining $P(f_1) \cap P(f_2)$ is totally dual integral. When $f_1, f_2$ are monotone, appending $x \ge 0$ preserves total dual integrality for $P_+(f_1) \cap P_+(f_2)$.

2. (**Polymatroid intersection min-max theorem**)

$$
\max \bigl\{ x(E) : x \in P(f_1) \cap P(f_2) \bigr\} = \min_{S \subseteq E} \bigl( f_1(S) + f_2(E \setminus S) \bigr),
$$

and when $f_1, f_2$ are monotone the same equality holds over $P_+(f_1) \cap P_+(f_2)$.

3. (**Integrality**) If $f_1$ and $f_2$ are integer-valued, then every extreme point of $P(f_1) \cap P(f_2)$ (and of $P_+(f_1) \cap P_+(f_2)$ when monotone) is integral, and the maximum in (2) is attained by an integral vector $x \in \mathbb{Z}^E$.

## Proof idea

For any $w \in \mathbb{Z}^E$ for which $\max \{ w^\top x : x \in P(f_1) \cap P(f_2) \}$ is finite, choose an optimal dual pair $(y^{(1)}, y^{(2)}) \ge 0$ minimizing $\sum_S (y^{(1)}_S + y^{(2)}_S) |S|(|E| - |S|)$. If any two incomparable (non-nested, including disjoint) sets $S, T$ both carry positive weight in $y^{(1)}$, shifting $\varepsilon = \min(y^{(1)}_S, y^{(1)}_T)$ from $S, T$ to $S \cup T, S \cap T$ (dropping $\emptyset$ when $S \cap T = \emptyset$, using $f_1(\emptyset) = 0$) preserves dual feasibility and cannot worsen the dual objective by submodularity of $f_1$, while strictly decreasing the quadratic tie-breaker. Hence the supports of $y^{(1)}$ and $y^{(2)}$ are two chains $\mathcal{C}_1, \mathcal{C}_2$. The constraint matrix of two chains has the consecutive-ones property (totally unimodular), so the dual LP has an integral optimal solution, proving (1). Setting $w = \mathbf{1}$ and uncrossing gives (2), and Edmonds–Giles gives (3).

## Depends on

- [Polymatroids and submodular base polyhedra](polymatroid-and-base-polyhedron.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Edmonds' polymatroid greedy theorem](edmonds-polymatroid-greedy-theorem.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)
- [Edmonds–Giles theorem](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §4.2, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 46 (§46.1), <https://link.springer.com/book/9783540443896>

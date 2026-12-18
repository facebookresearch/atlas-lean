# Edmonds' polymatroid greedy theorem

Maximizing any linear objective over the base polyhedron $B(f)$ (or polymatroid $P_+(f)$) of a submodular function is solved exactly by ordering elements in nonincreasing weight order and taking marginal increments, certifying total dual integrality and integrality for integer-valued $f$.

Let $E$ be a finite set of size $n \ge 0$ and let $f : 2^E \to \mathbb{R}$ be submodular with $f(\emptyset) = 0$. Given any weight vector $w \in \mathbb{R}^E$, order $E = \{e_1, \dots, e_n\}$ so that $w(e_1) \ge w(e_2) \ge \cdots \ge w(e_n)$, set $S_0 = \emptyset$ and $S_i = \{e_1, \dots, e_i\}$ for $1 \le i \le n$, and define $x^* \in \mathbb{R}^E$ by

$$
x^*(e_i) = f(S_i) - f(S_{i-1}) \qquad (i = 1, \dots, n).
$$

1. (**Base polyhedron optimality**) The vector $x^*$ is an extreme point of $B(f)$ and attains $\max_{x \in B(f)} w^\top x$; conversely, every extreme point of $B(f)$ arises from some ordering of $E$ in this way.
2. (**Polymatroid optimality**) If $f$ is monotone and $k$ is the largest index with $w(e_k) > 0$ (or $k = 0$ if $w \le 0$), then setting $x^+ (e_i) = f(S_i) - f(S_{i-1})$ for $i \le k$ and $x^+(e_i) = 0$ for $i > k$ yields an extreme point of $P_+(f)$ attaining $\max_{x \in P_+(f)} w^\top x$.
3. (**TDI and integrality**) The defining systems of $P(f)$, $B(f)$, and (when $f$ is monotone) $P_+(f)$ are totally dual integral; consequently, if $f$ is integer-valued, every extreme point of $P(f)$, $B(f)$, and $P_+(f)$ belongs to $\mathbb{Z}^E$.

## Proof idea

First check $x^* \in B(f)$: clearly $x^*(E) = f(S_n) - f(\emptyset) = f(E)$, and for any $S \subseteq E$, telescoping along the ordering and using diminishing marginal returns gives

$$
x^*(S) = \sum_{e_i \in S} \bigl(f(S_i) - f(S_{i-1})\bigr) \le \sum_{e_i \in S} \bigl(f(S \cap S_i) - f(S \cap S_{i-1})\bigr) = f(S).
$$

For optimality and TDI, set dual variables $y_{S_i} = w(e_i) - w(e_{i+1}) \ge 0$ for $1 \le i \le n - 1$, $y_E = w(e_n)$ (unrestricted in sign on the equality constraint $x(E) = f(E)$), and $y_S = 0$ elsewhere. Summation by parts yields $\sum_{S \ni e_i} y_S = w(e_i)$ and $\sum_S y_S f(S) = w^\top x^*$, certifying optimality of $x^*$ and dual integrality when $w \in \mathbb{Z}^E$. When $f$ is integer-valued, $x^*(e_i) = f(S_i) - f(S_{i-1}) \in \mathbb{Z}$ directly proves integrality of all vertices.

## Depends on

- [Polymatroids and submodular base polyhedra](polymatroid-and-base-polyhedron.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Diminishing marginal returns characterize submodularity](../../../ComputerScience/algorithm-design-and-optimization/greedy-algorithms-and-matroids/submodular-maximization-and-oracle-complexity/diminishing-marginal-returns.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)
- [Edmonds–Giles theorem](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- J. Edmonds, "Submodular functions, matroids, and certain polyhedra", in *Combinatorial Structures and Their Applications*, Gordon and Breach, 1970, 69–87 (reprinted in *Combinatorial Optimization — Eureka, You Shrink!*, LNCS 2570, Springer, 2003, 11–26), <https://doi.org/10.1007/3-540-36478-1_2>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §3.2, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 44 (§44.1), <https://link.springer.com/book/9783540443896>

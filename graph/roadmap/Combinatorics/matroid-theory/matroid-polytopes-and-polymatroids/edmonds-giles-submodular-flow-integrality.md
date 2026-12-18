# Edmonds–Giles submodular flow integrality theorem

The linear inequality system defining a submodular flow polyhedron over any crossing submodular function is totally dual integral, so whenever the arc bounds and crossing submodular function are integer-valued, the submodular flow polyhedron is integral (every minimal face contains an integer vector, and every extreme point is integral when pointed).

Let $D = (V, A)$ be a finite directed graph, let $\mathcal{C} \subseteq 2^V$ be a crossing family, let $f : \mathcal{C} \to \mathbb{R}$ be crossing submodular, and let $l : A \to \mathbb{R} \cup \{-\infty\}$ and $u : A \to \mathbb{R} \cup \{+\infty\}$ satisfy $l \le u$.

1. (**Total dual integrality**) The submodular flow linear system

$$
l(a) \le x(a) \le u(a) \; (a \in A), \qquad x(\delta^{\mathrm{in}}(U)) - x(\delta^{\mathrm{out}}(U)) \le f(U) \; (U \in \mathcal{C})
$$

is totally dual integral: for every integral cost vector $c \in \mathbb{Z}^A$ for which $\min \{ c^\top x : x \text{ is a submodular flow} \}$ is finite, the dual linear program has an integral optimal solution supported on a cross-free subfamily of $\mathcal{C}$.

2. (**Polyhedral integrality**) If $l$, $u$ (where finite), and $f$ are integer-valued, then the submodular flow polyhedron is integral: every minimal face contains an integral vector in $\mathbb{Z}^A$ (hence whenever a feasible submodular flow exists, an integral one exists, and when the polyhedron is pointed every extreme point is integral).

## Proof idea

For any integral cost vector $c \in \mathbb{Z}^A$ with finite minimum, choose an optimal dual solution $(y_U)_{U \in \mathcal{C}} \ge 0$ (together with bound multipliers) minimizing $\sum_{U \in \mathcal{C}} y_U |U|(|V| - |U|)$. Because $U \mapsto x(\delta^{\mathrm{in}}(U)) - x(\delta^{\mathrm{out}}(U))$ is modular and $f$ is crossing submodular, any crossing pair $U, W$ with $y_U, y_W > 0$ can be uncrossed to $U \cap W, U \cup W$ without increasing the dual objective while strictly lowering the tie-breaker. Hence the dual support $\mathcal{F} = \{ U \in \mathcal{C} : y_U > 0 \}$ is cross-free. The signed incidence matrix of a cross-free family against directed arcs is a network matrix and therefore totally unimodular, so the dual optimum can be taken integral. Vertex integrality for integer data follows directly from the Edmonds–Giles theorem for TDI systems.

## Depends on

- [Polymatroid sums and submodular flow models](polymatroid-union-and-submodular-flow-model.md)
- [Totally dual integral system](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/not-yet-classified/exists-int-vec.md)
- [Edmonds–Giles theorem](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- J. Edmonds and R. Giles, "A min-max relation for submodular functions on graphs", *Annals of Discrete Mathematics* 1 (1977), 185–204, Theorem 1, <https://doi.org/10.1016/S0167-5060(08)70734-9>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, Ch. 60 (§60.1), <https://link.springer.com/book/9783540443896>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §5.1, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>

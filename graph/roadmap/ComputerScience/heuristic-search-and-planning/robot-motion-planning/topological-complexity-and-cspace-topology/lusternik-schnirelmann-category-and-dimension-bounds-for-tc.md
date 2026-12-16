# Lusternik–Schnirelmann category, dimension, and product bounds for topological complexity

For any path-connected finite-dimensional CW complex $X$, Farber's unreduced topological complexity obeys $\operatorname{cat}(X) \le \mathrm{TC}(X)$, $\mathrm{TC}(X) \le 2\operatorname{cat}(X) - 1$, $\mathrm{TC}(X) \le 2\dim(X) + 1$, and $\mathrm{TC}(X \times Y) \le \mathrm{TC}(X) + \mathrm{TC}(Y) - 1$ for path-connected metric spaces $X$ and $Y$.

Recall that the (unreduced) **Lusternik–Schnirelmann category** $\operatorname{cat}(X) \ge 1$ of a topological space $X$ is the smallest integer $k$ for which $X$ can be covered by $k$ open subsets each contractible in $X$.

**Theorem (Farber, 2003).**

1. **Category lower and upper bounds.** For every path-connected space $X$, $\operatorname{cat}(X) \le \mathrm{TC}(X)$ and $\mathrm{TC}(X) \le \operatorname{cat}(X \times X)$. Moreover, for every path-connected finite-dimensional CW complex $X$,

    $$
    \operatorname{cat}(X) \le \mathrm{TC}(X) \le 2\operatorname{cat}(X) - 1 \le 2\dim(X) + 1.
    $$

2. **Product subadditivity.** For any path-connected metric spaces $X$ and $Y$,

    $$
    \mathrm{TC}(X \times Y) \le \mathrm{TC}(X) + \mathrm{TC}(Y) - 1.
    $$

**Theorem (Farber, 2004, Lemma 8.2).** If $G$ is a connected Lie group (such as $\mathrm{SO}(3)$ or a torus $T^k$), then

$$
\mathrm{TC}(G) = \operatorname{cat}(G).
$$

## Proof route

For $\operatorname{cat}(X) \le \mathrm{TC}(X)$, fixing $x_0 \in X$ and slicing each motion-planning domain $U_i \subseteq X \times X$ at $V_i = \{x \in X : (x, x_0) \in U_i\}$ yields an open cover of $X$ whose sets contract in $X$ via $H_i(x, t) = s_i(x, x_0)(t)$. Conversely, any null-homotopy of $W \subseteq X \times X$ deforms $(a, b) \in W$ to a fixed pair $(x_0, x_0)$, producing a continuous path from $a$ to $b$ via $x_0$, which proves $\mathrm{TC}(X) \le \operatorname{cat}(X \times X)$. On finite-dimensional CW complexes, standard Lusternik–Schnirelmann subadditivity for $\operatorname{cat}(X \times Y)$ and the dimension bound $\operatorname{cat}(Z) \le \dim(Z) + 1$ yield $\mathrm{TC}(X) \le 2\operatorname{cat}(X) - 1 \le 2\dim(X) + 1$, while the Schwarz-genus open-cover join construction yields part 2 (Farber 2003). For the Lie-group theorem, given a categorical cover $\{V_i\}$ of $G$ with contractions $h_i(g, t)$ from $g$ to $e$, setting $U_i = \{(a, b) : a^{-1} b \in V_i\}$ and $s_i(a, b)(t) = a\, h_i(a^{-1} b, 1 - t)$ constructs a continuous motion planner on $U_i$, giving $\mathrm{TC}(G) \le \operatorname{cat}(G)$.

## Depends on

- [Farber's topological complexity of a configuration space](farber-topological-complexity.md)
- [CW complexes](../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md)

## Proof depends on

- [Farber's topological complexity of a configuration space](farber-topological-complexity.md)
- [CW complexes](../../../../Topology/algebraic-topology/homotopy-theory/cw-complex.md)

## Sources

- M. Farber, *Topological Complexity of Motion Planning*, Discrete & Computational Geometry 29(2) (2003), 211–221, [doi:10.1007/s00454-002-0760-9](https://doi.org/10.1007/s00454-002-0760-9), Theorems 4, 5 and 11: category, dimension and product bounds for $\mathrm{TC}(X)$.
- M. Farber, *Instabilities of robot motion*, Topology and its Applications 140 (2004), 245–266, [doi:10.1016/j.topol.2003.07.011](https://doi.org/10.1016/j.topol.2003.07.011), arXiv:cs/0205015, Lemma 8.2: $\mathrm{TC}(G) = \operatorname{cat}(G)$ for connected Lie groups.
- M. Farber, *Invitation to Topological Robotics*, Zurich Lectures in Advanced Mathematics, European Mathematical Society, 2008, [doi:10.4171/054](https://doi.org/10.4171/054), Lusternik–Schnirelmann category and product bounds for topological complexity.

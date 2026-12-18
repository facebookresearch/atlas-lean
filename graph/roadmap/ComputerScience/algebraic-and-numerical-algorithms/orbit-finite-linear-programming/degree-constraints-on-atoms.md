# The degree constraints on atoms give a path and disjoint cycles

Let $\iota$ and $\zeta$ be distinct elements of the countably infinite set $\mathbb A$ of equality atoms. For each ordered pair of distinct atoms $\alpha,\beta$, let $e_{\alpha\beta}$ be a nonnegative integer at most $1$. Assume only finitely many entries are nonzero. Write

$$
p(\alpha)=\sum_{\beta\ne\alpha} e_{\beta\alpha},\qquad
q(\alpha)=\sum_{\beta\ne\alpha} e_{\alpha\beta}.
$$

Suppose $(p(\iota),q(\iota))=(0,1)$ and $(p(\zeta),q(\zeta))=(1,0)$, and that $p(\alpha)=q(\alpha)\leq 1$ at every other atom.

Draw an arc from $\alpha$ to $\beta$ exactly when $e_{\alpha\beta}=1$. After discarding isolated vertices, the graph is the vertex-disjoint union of a directed path from $\iota$ to $\zeta$ and finitely many directed cycles. The path may be a single arc, and there may be no cycles. Each cycle has at least two vertices.

## Depends on

- [Orbit-finite systems of linear inequalities](orbit-finite-systems-of-linear-inequalities.md)
- [Directed paths](../../../GraphTheory/directed-graphs/connectivity-of-directed-graphs/is-directed-path.md)
- [Directed cycle of a digraph](../../../GraphTheory/directed-graphs/erd-s-p-sa-property-for-directed-cycles/is-directed-cycle.md)

## Proof depends on

None.

## Sources

- A. Ghosh, P. Hofman and S. Lasota, [*Orbit-finite linear programming*](https://arxiv.org/abs/2302.00802v4), §2, Example 7 (ordered pairs of distinct atoms), and §9, p. 29, (42)–(44) and the paragraph following (44) (degree constraints and decomposition).

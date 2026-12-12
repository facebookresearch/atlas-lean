# Algebraic computation tree

An *algebraic computation tree* on inputs $x_1, \dots, x_n \in \mathbb{R}$ is a rooted binary tree whose vertices carry instructions. A vertex $v$ with one child computes a value $f_v := f_{v_1} \circ f_{v_2}$ with $\circ \in \{+, -, \times, /\}$, or $f_v := c \circ f_{v_1}$ for a real constant $c$, or $f_v := \sqrt{f_{v_1}}$, where each operand is an input $x_i$ or the value $f_{v_i}$ of an ancestor $v_i$; divisors must be nonzero and square-root arguments nonnegative on every input that reaches $v$. A vertex with two children tests $f_{v_1} > 0$, $f_{v_1} \ge 0$ or $f_{v_1} = 0$ and branches on the outcome. Each leaf is labelled YES or NO. Every input $x$, including the empty tuple when $n = 0$, has a defined run from the root to a leaf.

## Remarks

The source's claims beyond the statement above. "We say that the computation tree T solves the membership problem for W if the answer returned is correct for every input x ∈ Rⁿ. Let cost(x, T) denote the number of vertices that x passes through. The complexity of T, C(T), is given by the maximum of cost(x, T) for any x." and "Now let C(W) be the minimum C(T) for any algebraic computation tree T that solves the membership problem for W." (Section 2, p. 81). For the trees above, [the worst-case cost is attained](complexity-spec.md), [the least solving-tree cost is attained](membership-complexity-spec.md) when some tree solves the problem, and [the membership complexity is infinite exactly when no tree solves it](membership-complexity-eq-top-iff.md).

## Related topics

- [Algebraic decision tree](algebraic-decision-tree.md)

## Sources

- M. Ben-Or, "Lower bounds for algebraic computation trees", *Proceedings of the 15th Annual ACM Symposium on Theory of Computing*, 1983, pp. 80–86, <https://doi.org/10.1145/800061.808735>: Section 2 (the algebraic computation tree model, $\mathrm{cost}(x, T)$, $C(T)$ and $C(W)$)

# A geometric diameter bound subordinate to an open cover

Let $K$ be a compact pseudometric space, $X$ a topological space, $g:K\to X$ continuous, and $(U_i)_{i\in I}$ any indexed open cover of $X$. For real numbers $0\leq q<1$ and $L\geq0$, there exists $k\geq0$ such that every nonempty subset $A\subseteq K$ with $\operatorname{diam}A\leq q^kL$ satisfies $g(A)\subseteq U_i$ for some $i$. This includes $L=0$ and $q=0$.

## Source formulation

### Exists pow mul diam subordinate of compact

Geometric-decay subordinate cover for a compact pseudometric domain:
for `0 ≤ q`, `q < 1`, and `0 ≤ C` there is `k` so that every nonempty set with diameter at most
`q ^ k * C` has `g`-image subordinate to the given open cover.

## Sources

- [Native construction or theorem](https://github.com/facebookresearch/atlas-lean/blob/887f3c20f9905a65622026a8987ebb04048040b4/MathlibExt/Topology/MetricSpace/CompactCover.lean#L66), `Metric.exists_pow_mul_diam_subordinate_of_compact`, with its surrounding signature guards.

# Zone abstract transformers and shortest-path closure

In the zone (difference-bound matrix) domain augmented with a special zero variable, the abstract transformers for difference assignments, constant assignments, variable forgetting, and difference guards are sound on all matrices and exact on shortest-path-closed matrices.

Let $\mathbb{I} \in \{\mathbb{Z}, \mathbb{Q}, \mathbb{R}\}$, let $V = \{v_1, \dots, v_N\}$ be program variables, and adjoin a distinguished zero variable $v_0$ pinned to $0$ so that unary bounds $v_j \le c$ and $-v_i \le c$ become difference constraints $v_j - v_0 \le c$ and $v_0 - v_i \le c$. Represent a zone by an $(N+1) \times (N+1)$ [difference-bound matrix](../../static-analysis/sound-optimal-and-complete-abstractions/difference-bound-matrices-and-octagons.md) $m$ over $\mathbb{I} \cup \{+\infty\}$ whose concretization is $Z(m) = \{(s_1, \dots, s_N) \in \mathbb{I}^N \mid (0, s_1, \dots, s_N) \in D(m)\}$. Let $m^*$ denote its [shortest-path closure](../../static-analysis/sound-optimal-and-complete-abstractions/shortest-path-closure-is-a-normal-form-for-differ.md), computed in $O(N^3)$ time by the [Floyd–Warshall algorithm](../../../graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-spec.md), with $\bot$ returned whenever a strictly negative diagonal entry appears.

For a nonempty shortest-path-closed DBM $m = m^*$, variable index $k \in \{1, \dots, N\}$, and constant $c \in \mathbb{I}$, define the four standard zone transformers:

1. **Variable forget ($v_k := *$):** set $m'_{k j} = m'_{i k} = +\infty$ for all $i, j \neq k$ and $m'_{k k} = 0$.
2. **Invertible translation ($v_k := v_k + c$):** set $m'_{k j} = m_{k j} - c$ ($j \neq k$) and $m'_{i k} = m_{i k} + c$ ($i \neq k$).
3. **Copy-offset ($v_k := v_\ell + c$, $\ell \neq k$, including $v_k := c$ for $\ell = 0$):** forget $v_k$, set $m'_{\ell k} = c$ and $m'_{k \ell} = -c$, and apply shortest-path closure.
4. **Difference guard ($v_j - v_i \le c$):** replace $m_{i j}$ by $\min(m_{i j}, c)$ and apply shortest-path closure (returning $\bot$ if a strictly negative cycle arises).

**Theorem.** Each of the four zone transformers is sound on arbitrary DBMs and exact (optimal) on every nonempty shortest-path-closed DBM $m = m^*$:

1. Variable forget preserves closure and satisfies $Z(m') = \{s[v_k \mapsto t] \mid s \in Z(m),\; t \in \mathbb{I}\}$.
2. Invertible translation preserves closure and satisfies $Z(m') = \{s[v_k \mapsto s_k + c] \mid s \in Z(m)\}$.
3. Copy-offset yields the exact image $\{s[v_k \mapsto s_\ell + c] \mid s \in Z(m)\}$.
4. Difference guard yields the exact intersection $\{s \in Z(m) \mid s_j - s_i \le c\}$, and returns $\bot$ if and only if that intersection is empty.

## Depends on

- [Difference-bound matrices and octagons](../../static-analysis/sound-optimal-and-complete-abstractions/difference-bound-matrices-and-octagons.md)
- [Shortest-path closure is a normal form for difference-bound matrices](../../static-analysis/sound-optimal-and-complete-abstractions/shortest-path-closure-is-a-normal-form-for-differ.md)
- [Floyd–Warshall computes shortest-path distances](../../../graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-spec.md)

## Proof depends on

- [Domain of a difference-bound matrix](../dbm-domain.md)
- [Shortest-path closure is a normal form for difference-bound matrices](../../static-analysis/sound-optimal-and-complete-abstractions/shortest-path-closure-is-a-normal-form-for-differ.md)
- [Floyd–Warshall computes shortest-path distances](../../../graph-algorithms/shortest-paths/floyd-warshall-algorithm/floyd-warshall-distance-spec.md)

## Sources

- A. Miné, "A new numerical abstract domain based on difference-bound matrices", *PADO 2001*, LNCS 2053, Springer, 2001, pp. 155–172, Sections 3–4, <https://doi.org/10.1007/3-540-44978-7_10>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.4, <https://doi.org/10.1561/2500000034>

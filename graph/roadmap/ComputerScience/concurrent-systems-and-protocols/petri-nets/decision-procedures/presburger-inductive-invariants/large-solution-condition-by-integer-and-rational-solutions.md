# The large solution condition by integer and rational solutions

A [marked reachability graph sequence](marked-reachability-graph-sequences.md) $U$, with marked reachability graphs $M_j = (m_j, x_j, G_j, x_j', m_j')$ and $G_j = (Q_j, \Sigma, T_j)$, satisfies the [large solution condition](characteristic-system-of-a-reachability-graph-sequence.md) if and only if

1. its characteristic system has a solution with components in $\mathbb{Z}$, and
2. its homogeneous characteristic system has a solution $(s_{0,j}, \mu_{0,j}, s_{0,j}')_j$ with components in $\mathbb{Q}$ such that, for every $j$, $s_{0,j}[i] > 0$ for every $i$ with $m_j[i] = \top$, $\mu_{0,j}(t) > 0$ for every $t \in T_j$, and $s_{0,j}'[i] > 0$ for every $i$ with $m_j'[i] = \top$.

## Depends on

- [Marked reachability graph sequences](marked-reachability-graph-sequences.md)
- [Characteristic system, large solution condition and loop conditions](characteristic-system-of-a-reachability-graph-sequence.md)

## Proof depends on

None.

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Lemma 3.5 and its proof, pp. 7–8.

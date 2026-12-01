# Depth of a finite set of nodes

Let $K$ be a natural number, with the nodes $(h, i)$, $h \ge 0$ and $0 \le i \le K^h - 1$, of a
[hierarchical partition](hierarchical-partition.md) with branching factor $K$. The *depth* of a nonempty
[finite](../../../../../SetTheory/finite-sets/finite-set.md) set $T$ of nodes is the largest depth $h$ of a node
$(h, i) \in T$: the [maximum](../../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md) of the
nonempty finite set of the depths of the nodes of $T$.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances in
  Neural Information Processing Systems 24 (NeurIPS 2011), Section 4.1 and Figure 2, where each sweep of SOO runs over
  the depths from $0$ to $\min(\operatorname{depth}(T_t), h_{\max}(t))$, with $\operatorname{depth}(T_t)$ the depth of
  its current tree $T_t$.

## Depends on

- [Hierarchical partition](hierarchical-partition.md)
- [Finite set](../../../../../SetTheory/finite-sets/finite-set.md)
- [Maximum of a nonempty finite set](../../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)

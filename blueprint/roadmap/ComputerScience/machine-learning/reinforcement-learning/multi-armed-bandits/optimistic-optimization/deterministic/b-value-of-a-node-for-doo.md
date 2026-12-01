# B-value of a node for DOO

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a set $\mathcal X$ with
branching factor $K$, let $f \colon \mathcal X \to \mathbb{R}$, and let $\delta \colon \mathbb{N} \to \mathbb{R}$. The
*b-value* of a node $(h, i)$ for $f$ and $\delta$ is

$$
b_{h,i} = f(x_{h,i}) + \delta(h).
$$

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1 and Figure 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3 and Figure 3.6.

## Depends on

- [Hierarchical partition](../hierarchical-partition.md)

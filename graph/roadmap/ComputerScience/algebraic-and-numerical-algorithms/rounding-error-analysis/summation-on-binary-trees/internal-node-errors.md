# Expansion of the error over internal nodes

Sum $n\ge1$ exactly stored floating-point inputs on a binary tree with root $r$ and set $I$ of internal vertices. Let $s_v$ be the exact sum of the leaves below $v$ and $\widehat s_v$ its computed value. At each $v\in I$ with children $a,b$, assume $\widehat s_v=(\widehat s_a+\widehat s_b)(1+\delta_v)$ with $|\delta_v|\le u$ for a common $0<u<1$. Assume no overflow or underflow. Write $A(v)$ for the strict ancestors of $v$, including the root if $v\ne r$ but never $v$ itself. Then

$$
\widehat s_r-s_r=\sum_{v\in I}s_v\delta_v\prod_{w\in A(v)}(1+\delta_w).
$$

The root's own term has an empty product, equal to one. For a single input the sum on the right is empty and the error is zero.

## Depends on

- [Binary summation tree](summation-tree.md)
- [Relative-error model for a rounded addition](addition-model.md)

## Proof depends on

- [Error recurrence at a rounded addition](node-error-recurrence.md)

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §2.1, Lemma 2.3, equation (2.1); see also the parent-error recurrence in the proof of Lemma 2.6.

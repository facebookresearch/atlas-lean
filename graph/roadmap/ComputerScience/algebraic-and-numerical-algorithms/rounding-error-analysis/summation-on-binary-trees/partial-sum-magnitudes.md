# Total magnitude of the exact partial sums

Let $x_1,\ldots,x_n$ be the real values of the $n\ge1$ inputs to a binary summation tree of height $h$. Write $I$ for its internal vertices and $s_v$ for the exact sum of the inputs in the subtree rooted at $v$. Then

$$
\sum_{v\in I}|s_v|\le h\sum_{j=1}^n |x_j|.
$$

Only additions count on the left: the root is included if it is an addition, and no input leaf is counted. For one input both sides are zero.

## Proof

Hallman and Ipsen bound each $|s_v|$ by the sum of the absolute values of its leaves. When these bounds are added in the opposite order, $|x_j|$ is counted once for each internal ancestor of its leaf, hence at most $h$ times.

## Depends on

- [Binary summation tree](summation-tree.md)

## Proof depends on

None.

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §2, Lemma 2.2, first inequality and its proof.

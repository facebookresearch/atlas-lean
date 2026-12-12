# Error recurrence at a rounded addition

Consider an internal vertex $v$ of a binary summation tree with children $a,b$. For a vertex $k$, write $s_k$ for its exact subtree sum, $\widehat s_k$ for its computed value and $e_k=\widehat s_k-s_k$ for its signed error. An exactly stored input has $e_k=0$. Suppose the addition at $v$ satisfies the relative-error model, with unit roundoff $0<u<1$ and local error $|\delta_v|\le u$:

$$
\widehat s_v=(\widehat s_a+\widehat s_b)(1+\delta_v).
$$

Then the error at the parent is

$$
e_v=(e_a+e_b)(1+\delta_v)+s_v\delta_v.
$$

## Depends on

- [Binary summation tree](summation-tree.md)
- [Relative-error model for a rounded addition](addition-model.md)

## Proof depends on

None.

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §2.1, proof of Lemma 2.6 (expansion of the computed parent in terms of the two child errors).

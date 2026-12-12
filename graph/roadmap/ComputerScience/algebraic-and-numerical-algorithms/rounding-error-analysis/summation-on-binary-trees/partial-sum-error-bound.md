# Deterministic error bound in terms of the partial sums and tree height

Sum $n\ge1$ exactly stored floating-point inputs $x_1,\ldots,x_n$ on a binary tree of height $h$ with root $r$. Let $I$ be the set of internal vertices, $s_v$ the exact sum of the leaves below vertex $v$, and $\widehat s_v$ its computed value. Each leaf returns its input. Assume no overflow or underflow and a common unit roundoff $0<u<1$. At each addition $v$ of children $a,b$, write $\widehat s_v=(\widehat s_a+\widehat s_b)(1+\delta_v)$ with $|\delta_v|\le u$.

With $A(v)$ the strict ancestors of $v$ and $\lambda_h=(1+u)^h$, the following bounds hold:

$$
\begin{aligned}
|\widehat s_r-s_r|
&\le \sum_{v\in I}|s_v|\,|\delta_v|\prod_{w\in A(v)}|1+\delta_w|\\
&\le \lambda_h u\sum_{v\in I}|s_v|\\
&\le \lambda_h h u\sum_{j=1}^n |x_j|.
\end{aligned}
$$

The root has no strict ancestor, so its product is one. When $n=1$, the tree has height zero, there are no additions, and the error and all three upper bounds are zero. No restriction $hu<1$ is required.

## Proof

Hallman and Ipsen take absolute values in the internal-node expansion and bound each product by $\lambda_h$. Their partial-sum magnitude lemma gives the last inequality.

## Depends on

- [Binary summation tree](summation-tree.md)
- [Relative-error model for a rounded addition](addition-model.md)

## Proof depends on

- [Expansion of the error over internal nodes](internal-node-errors.md)
- [Total magnitude of the exact partial sums](partial-sum-magnitudes.md)

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §2.1, Theorem 2.4 and proof; §1.2, equation (1.1).

# From a zero term to a constant run

Fix integers $k\ge2$ and $\alpha\ge2$. Given a $k$-regular sequence $f$ over $\mathbb Z$, set $f(j)=1$ for $j<0$ and define $g(0)=1$ and

$$
g(n)=g(n-1)+\prod_{h=1}^{\alpha-1}f(n-h)^2\qquad(n\ge1).
$$

A finite representation of $g$ as a $k$-regular sequence is effectively computable from one of $f$. The sequence $g$ is nondecreasing, and it has a run of at least $\alpha$ equal consecutive terms if and only if $f$ has a zero term.

## Why the increments vanish

The increments are termwise products of shifted squares, and $g$ is obtained by partial summation. For a fixed shift $h$, convolution with the sequence that is $1$ at $h$ and $0$ elsewhere delays a sequence by $h$ places; the initial $h$ values can be filled with ones. Thus the operations are effective. Every increment is nonnegative. If $f(j)=0$ for $j\ge0$, all increments at $j+1,\ldots,j+\alpha-1$ contain $f(j)^2$. Hence $g(j),\ldots,g(j+\alpha-1)$ are equal. If $f$ has no zero term, every factor is nonzero, including the padded ones, so every increment is strictly positive.

For $\alpha=2$ there is just one squared term per increment:

$$
g(n)=1+\sum_{j=0}^{n-1}f(j)^2.
$$

## Depends on

- [$k$-regular sequence](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)

## Proof depends on

- [Effective operations on regular sequences](effective-sequence-operations.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.5 and §5, proof of Theorem M.

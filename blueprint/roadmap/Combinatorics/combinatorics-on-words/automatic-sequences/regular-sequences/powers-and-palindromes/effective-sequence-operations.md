# Effective operations on regular sequences

Fix an integer $k\ge2$. Given finite representations of two $k$-regular sequences $a,b$ over $\mathbb Z$, one can compute representations of their sum, their termwise product, and their convolution. The respective terms at $n\ge0$ are

$$
a(n)+b(n),\qquad a(n)b(n),\qquad (a*b)(n)=\sum_{j=0}^{n}a(j)b(n-j).
$$

The distinction between the two products matters for the pattern reductions. Squaring each entry uses the termwise product; accumulating the entries uses convolution with the constant sequence $1$.

## Depends on

- [$k$-regular sequence](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)

## Proof depends on

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4 and the closure theorem in §1.5, parts (a)–(c).

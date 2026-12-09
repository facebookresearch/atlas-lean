# Effective termwise multiplication of $k$-regular sequences

Fix an integer $k\ge 2$. From finite representations of two $k$-regular sequences $a,b$ over $\mathbb Z$, one can compute a representation of the $k$-regular sequence $n\mapsto a(n)b(n)$, for $n\in\mathbb N_0$.

For each digit, take the Kronecker product of its two matrices. Taking the tensor products of the initial rows and of the final columns gives the product of the two outputs on the same digit word.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)

## Proof depends on

- [Regularity from a linear representation over a Noetherian ring](../is-kregular-sequence-over-2.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4 and §1.5, closure theorem (b).

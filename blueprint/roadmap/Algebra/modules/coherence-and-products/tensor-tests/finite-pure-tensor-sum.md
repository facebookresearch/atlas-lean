# Every tensor has a finite pure-tensor sum

For a commutative ring $R$ and any $R$-modules $M,N$, every $z\in M\otimes_RN$ is a sum $\sum_{j=1}^n m_j\otimes n_j$ for some $n\in\mathbb N$. The empty sum represents zero.

## Proof sketch

In the free-module quotient construction, the classes of pairs $(m,n)$ generate the tensor product. A representative is a finite linear combination of these pairs. Absorb each coefficient into its first tensor factor by bilinearity. The zero tensor can be represented by the empty sum.

## Depends on

- [Modules over a semiring](../../module.md)
- [Tensor products of modules](../../tensor-products/tensor-product.md)

## Sources

- The Stacks Project, [Lemma 10.12.2, tag 00CX, free-module quotient construction](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L1743-L1765).

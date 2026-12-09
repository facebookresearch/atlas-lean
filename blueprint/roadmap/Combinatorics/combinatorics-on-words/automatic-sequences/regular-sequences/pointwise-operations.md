# Effective sums and products of regular sequences

Fix $k\ge 2$ and a subring $S$ of the real algebraic numbers. Given finite linear representations over $S$ of two $k$-regular sequences $a$ and $b$, one can compute such representations for their pointwise sum $n\mapsto a(n)+b(n)$ and their pointwise product $n\mapsto a(n)b(n)$. This product multiplies values at the same index; it is not convolution.

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)

## Proof depends on

- [Regular sequences have linear representations](has-klinear-representation-2.md)

## Proof outline

For the sum, take the direct sum of the two digit matrices at each digit, concatenate the initial rows, and stack the final columns. For the product, take the tensor product of the two representations: multiplying the digit matrices in order gives the tensor product of the two digit products. Contracting with the tensor-product row and column then gives $a(n)b(n)$. The constructions use only arithmetic in $S$.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §§1.4–1.5, closure theorem, parts (a) and (b).

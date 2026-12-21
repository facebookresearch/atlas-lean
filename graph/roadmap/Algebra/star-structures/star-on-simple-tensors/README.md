# Star on simple tensors

Let $R$ be a commutative semiring with an additive, product-reversing involution. Let $E$ and $F$ be additive commutative monoids and $R$-semimodules, each with an additive involution satisfying $(r\cdot z)^*=r^*\cdot z^*$ for every scalar $r$ and element $z$ of that semimodule. For $x\in E$ and $y\in F$, the star on the tensor product satisfies $(x\otimes_R y)^*=x^*\otimes_R y^*$. No multiplication on either factor is required.

## Idea

Tensor balancing identifies $(r\cdot x)\otimes y$ with $x\otimes(r\cdot y)$. Starring either representative moves the scalar $r^*$ between the starred factors, so the two expressions still agree.

## Statements

- [Star on simple tensors — statement](statement.md) (`TensorProduct.star_tmul`)

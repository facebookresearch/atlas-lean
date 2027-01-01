# Algebraic coefficients of an idempotent after scalar extension

Let $L/k$ be any field extension and $A$ a commutative $k$-algebra with identity. Suppose $a_1,\ldots,a_m\in A$ are linearly independent over $k$ and $x_1,\ldots,x_m\in L$. If

$$
e=\sum_{i=1}^m a_i\otimes x_i\in A\otimes_k L
\quad\text{satisfies}\quad e^2=e,
$$

then each $x_i$ is algebraic over $k$. Neither $A$ nor $L$ need be finitely generated over $k$.

The independence condition matters: the zero tensor can be written as $1\otimes x-1\otimes x$ even when $x$ is transcendental.

## Depends on

- [Idempotent element for a multiplication](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [The product of two elementary tensors](../../../../RingTheory/algebras-and-differentials/tensor-products-and-base-change-of-algebras/multiplication-of-pure-tensors/the-product-of-two-elementary-tensors.md)
- [Algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md)

## Proof depends on

- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Idempotent generators of finitely generated ideals](../../../../RingTheory/commutative-rings/pure-ideals-and-finitely-generated-idempotent-id/idempotent-generator.md)

## Sources

Derived here by comparing the two embeddings of $L$ into $L\otimes_k L$.

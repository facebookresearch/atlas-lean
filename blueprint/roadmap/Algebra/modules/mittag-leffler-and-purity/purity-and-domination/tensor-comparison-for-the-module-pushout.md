# Tensor comparison for the module pushout

For the ordinary module pushout $T$ of $f:P\to M$ and $g:P\to Q$ over a
commutative unital ring $R$, let $N$ be any $R$-module. The canonical map
from the pushout of $f\otimes_R 1_N$ and $g\otimes_R 1_N$ to $T\otimes_R N$
is a linear isomorphism, and on both pushout legs it agrees with the tensor
of the corresponding original leg. No module is assumed flat or finite.

## Proof sketch

Tensor the right-exact presentation $P\xrightarrow{(g,-f)}Q\oplus M\to T\to0$
with $N$. The binary sum comparison sends $(q,m)\otimes n$ to
$(q\otimes n,m\otimes n)$. Its inverse tensors the two summand inclusions
with $1_N$ and adds the results. The two composites are identity by
checking on pure tensors and on both summand inclusions. Under this
identification the relation map is $(g\otimes 1_N,-f\otimes 1_N)$.
Taking its cokernel gives the claimed isomorphism with the stated legs.

## Sources

- [The Stacks Project, Algebra, tensoring a module pushout](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20795-L20813)
- [The Stacks Project, Algebra, tensor product of a binary sum](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L1778-L1792)
- [Mathlib, binary tensor comparison and its pure-tensor formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Prod.lean#L58-L72)

## Depends on

- [Ordinary module pushout quotient](ordinary-module-pushout-quotient.md)
- [Tensor products of modules](../../tensor-products/tensor-product.md)

## Proof depends on

- [Tensoring on the right preserves a right-exact pair](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/tensor-preserves-right-exact-pairs.md)
- [Tensoring on the right preserves surjections](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/right-tensor-preserves-surjections.md)

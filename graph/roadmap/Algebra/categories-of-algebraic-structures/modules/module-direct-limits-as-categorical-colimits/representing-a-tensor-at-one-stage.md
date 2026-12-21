# Every tensor has a representative in a finitely generated first factor

Let $M$ and $N$ be semimodules over a commutative semiring $R$ with identity. For any $u\in M\otimes_R N$, there exist a finitely generated subsemimodule $P\subseteq M$ and an element $t\in P\otimes_R N$ whose image in $M\otimes_R N$ is $u$. The map is induced by the inclusion $P\hookrightarrow M$ on the first factor and the identity on $N$.

The stage may depend on $u$. The representative $t$ is a tensor-product element; it need not be a single pure tensor.

## Related results

- [The tensor product as a direct limit over finitely generated subsemimodules](tensor-product-as-a-direct-limit.md)
- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Corollary (7.8)(1), pp. 43–44, for existence of representatives in filtered direct limits of ordinary modules, and Corollary (8.13), p. 51, for preservation by tensoring over rings. The pinned theorem allows commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TensorProduct.exists_of_fg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/DirectLimitFG.lean#L202 "TensorProduct.exists_of_fg").

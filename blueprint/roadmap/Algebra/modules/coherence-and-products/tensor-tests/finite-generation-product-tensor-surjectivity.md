# Finite generation makes all product comparisons surjective

If $M$ is finitely generated over a commutative ring $R$, then $\Pi_M:M\otimes_R\prod_iN_i\to\prod_i(M\otimes_RN_i)$ is surjective for every family of $R$-modules, with arbitrary index set.

## Proof sketch

Choose a surjection $R^n\to M$. Tensor surjectivity makes the vertical maps in the product-comparison square surjective. Their product is surjective by coordinatewise choice, also available by applying product right exactness to the kernel inclusions. The top comparison is bijective because the first factor is finite free. Unrestricted factor naturality gives the commuting square, hence surjectivity of the bottom comparison.

## Depends on

- [The tensor comparison with an arbitrary product](arbitrary-product-tensor-comparison.md)
- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md)

## Proof depends on

- [Finite generation gives a finite free surjection](finite-free-surjection-from-finite-generation.md)
- [Tensoring on the right preserves surjections](../../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/right-tensor-preserves-surjections.md)
- [Products preserve right-exact module pairs](../../finite-presentations-and-tensor-products/products-preserve-right-exact-module-pairs.md)
- [Pi Right Hom finite Free bijective](../../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-finite-free-bijective.md)
- [Pi Right Hom factor naturality](../../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-factor-naturality.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21163), 059J(1)⇒(2).

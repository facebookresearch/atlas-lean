# Finite presentations commute with products under tensor

Let \(R\) be a commutative ring, \(C\) a finitely presented \(R\)-module, and \((N_i)_{i\in I}\) any family of \(R\)-modules. The canonical \(R\)-linear map \(C\otimes_R\prod_{i\in I}N_i\longrightarrow\prod_{i\in I}(C\otimes_R N_i)\), sending \(c\otimes(n_i)_{i\in I}\) to \((c\otimes n_i)_{i\in I}\), is an isomorphism.

A module is finitely presented if it admits a right-exact presentation \(R^m\to R^n\to C\to0\) with both ranks finite.

## Proof sketch

Choose such a presentation and put \(P=\prod_{i\in I}N_i\). Tensoring the presentation by \(P\) gives a right-exact row. Tensoring by each \(N_i\), then taking their product, gives the second right-exact row. Naturality in the coefficient module supplies the commutative squares for both presentation maps. The two comparison maps for the finite free modules are isomorphisms. Append two zero groups to both rows and apply the five lemma to the underlying additive groups: the comparison at \(C\) is bijective, hence an \(R\)-linear isomorphism.

## Depends on

- [Module over a semiring](../module.md)
- [Tensor product](../tensor-products/tensor-product.md)

## Proof depends on

- [finite presentation right exact free ladder](../finitely-presented-modules/finite-presentation-right-exact-free-ladder.md)
- [tensor preserves right exact pairs](../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/tensor-preserves-right-exact-pairs.md)
- [right tensor preserves surjections](../../../LinearAlgebra/multilinear-algebra/right-exactness-and-quotients-of-tensor-products/right-tensor-preserves-surjections.md)
- [products preserve right exact module pairs](products-preserve-right-exact-module-pairs.md)
- [pi right hom finite factor bijective](../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-finite-factor-bijective.md)
- [pi right hom factor naturality](../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-factor-naturality.md)
- [original grp cat five lemma](../../not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)

## Sources

- The Stacks Project, [Proposition 10.89.3, Tag 059K](https://stacks.math.columbia.edu/tag/059K), proof of (1) implies (2); [fixed source edition](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21206).

# Finite presentations commute with products under tensor

For a commutative ring R, a finitely presented R-module C, and any family (N_i), the canonical map C⊗_R(∏_iN_i)→∏_i(C⊗_RN_i) is an isomorphism.

## Proof sketch

Choose f:R^(Fin n)→C and g:R^(Fin m)→R^(Fin n) with f surjective and im(g)=ker(f), using the native finite-presentation ladder. Put P=∏_iN_i. Global rTensor_exact gives exactness of R^m⊗P→R^n⊗P→C⊗P, and rTensor_surjective gives surjectivity of the second arrow. Applying the same two results to every N_i and then the explicit product-right-exactness lemma gives the second right-exact row. The canonical product comparison maps make the squares commute by unrestricted factor naturality, including the square involving f:R^n→C; C need not be projective. Only the first two vertical maps use finite-factor bijectivity, specialized to the finite free modules R^(Fin m) and R^(Fin n). Append two zero groups to each row and apply the original group five lemma after viewing the additive groups multiplicatively. The four outside maps are isomorphisms, so the third canonical comparison is bijective and hence an R-linear equivalence. Arbitrary product indices, arbitrary N_i, zero modules and zero presentation ranks are retained.

## Depends on

- [module](../module.md)

## Proof depends on

- [finite presentation right exact free ladder](finite-presentation-right-exact-free-ladder.md)
- [tensor preserves right exact pairs](tensor-preserves-right-exact-pairs.md)
- [right tensor preserves surjections](right-tensor-preserves-surjections.md)
- [products preserve right exact module pairs](products-preserve-right-exact-module-pairs.md)
- [pi right hom finite factor bijective](../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-finite-factor-bijective.md)
- [pi right hom factor naturality](../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-factor-naturality.md)
- [original grp cat five lemma](../../not-yet-classified/exactness-transport/original-grp-cat-five-lemma.md)

## Sources

- The Stacks Project, Interchanging direct products with tensor. — [checked edition](https://stacks.math.columbia.edu/tag/059K), Proposition 10.89.3, implication (1)⇒(2), whole finite-presentation proof; checked saved HTML.

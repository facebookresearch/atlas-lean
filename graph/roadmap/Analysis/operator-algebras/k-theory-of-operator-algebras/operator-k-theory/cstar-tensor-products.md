# Spatial and maximal C-star tensor products

Let $A,B$ be complex C-star algebras, possibly nonunital. On the
algebraic complex tensor product $A\odot B$, multiplication and star are

$$
 (a\otimes b)(a'\otimes b')=aa'\otimes bb',
 \qquad (a\otimes b)^*=a^*\otimes b^*.
$$

For faithful star representations $\pi:A\to B(H)$ and
$\rho:B\to B(K)$, the spatial norm is

$$
 \left\|\sum_i a_i\otimes b_i\right\|_{\min}
 =\left\|\sum_i\pi(a_i)\otimes\rho(b_i)\right\|_{B(H\otimes K)}.
$$

Here the Hilbert tensor product uses its completed inner-product norm.
Independence of the two faithful representations is part of the
construction of $A\otimes_{\min}B$.

The maximal norm is the supremum of
$\|\sum_i\pi(a_i)\rho(b_i)\|$ over star representations of $A,B$ on a
common Hilbert space whose images commute. The completion is
$A\otimes_{\max}B$. The identity of the algebraic tensor product extends
to the canonical surjective star homomorphism
$A\otimes_{\max}B\to A\otimes_{\min}B$.

For explicitly graded algebras, homogeneous tensors instead satisfy

$$
 (a\widehat\otimes b)(a'\widehat\otimes b')
 =(-1)^{|b||a'|}aa'\widehat\otimes bb',
 \qquad
 (a\widehat\otimes b)^*
 =(-1)^{|a||b|}a^*\widehat\otimes b^*.
$$

For graded faithful representations on graded Hilbert spaces, the spatial
operator of a homogeneous tensor is
$\pi(a)\Gamma_H^{|b|}\otimes\rho(b)$. This implements the two signs.
An ordinary ungraded representation is used when both gradings are trivial.

Taking $B=\mathcal K(\ell^2(\mathbb N))$ gives compact stabilization.
Its finite corner $M_n(A)$ has the original C-star matrix norm, and the
corner $x\mapsto\operatorname{diag}(x,0)$ is isometric. The norm completion
of these corners is identified with $A\otimes_{\min}\mathcal K$.

These definitions include zero coefficient algebras and do not require
separability, nuclearity, a unit, or a finite-dimensional representation.

## Depends on

- [Nonunital C-star algebras](../../cstar-foundations/cstar-algebra.md).
- [Explicit C-star gradings](../../graded-c-star-algebras/gradings-of-c-algebras/grading/cstar-grading.md).
- [Completed interior tensor product](../../hilbert-c-star-modules/interior-tensor-products-of-hilbert-c-modules/the-literal-completed-balanced-internal-tensor/completed-tensor.md).
- [Completed tensor grading](../../graded-c-star-algebras/graded-hilbert-c-modules/gradings-on-completed-internal-tensors/completed-grading.md).
- [C-star seminorms](../../c-star-algebra-constructions/c-seminorms-and-enveloping-completions/seminorm/cstar-seminorm.md).
- [Signed algebraic tensor carrier](../../graded-c-star-algebras/graded-tensor-products/algebraic-operations/algebraic-tensor-product.md).
- [Finite-matrix zero-padding homomorphism](../matrix-amplification-padding-and-cuntz-folds/padding/zero-extend-star-alg-hom.md).

## Proof depends on

- [Gelfand–Naimark representation](../../cstar-foundations/c-star-algebra-gelfand-naimark.md).
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md).
- [Completion in a C-star seminorm](../../c-star-algebra-constructions/c-seminorms-and-enveloping-completions/seminorm-non-unital-completion/non-unital-completion.md).
- [Koszul product sign for homogeneous tensors](../../graded-c-star-algebras/graded-tensor-products/algebraic-operations/tmul-mul-tmul-of-mem.md).
- [Star of a homogeneous elementary tensor](../../graded-c-star-algebras/graded-tensor-products/algebraic-operations/star-tmul-of-mem.md).
- [Isometry of finite-matrix zero-padding](../matrix-amplification-padding-and-cuntz-folds/padding/zero-extend-star-alg-hom-isometry.md).

## Expansion

Allow independent coefficient algebras and representation Hilbert spaces;
no common carrier or separability restriction is imposed.

Separate the spatial Hilbert representation, faithfulness and independence
of the spatial norm, the maximal norm and its universal property, and the
graded sign rules. Then identify the finite corners with their inherited
norms and prove density in compact stabilization. The norm and universal
property must belong to the constructed completion.

## Sources

- Gerard J. Murphy, *C*-Algebras and Operator Theory*.
- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#c-star-tensor-scope).

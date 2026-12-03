# Tensor products and nuclearity

The statements below develop tensor products and nuclearity.

## Statements

- [Graded spatial C*-tensor products](graded-spatial-cstar-tensor-product.md)
- [Maximal C*-tensor products](maximal-cstar-tensor-product.md)
- [Nuclear complex C*-algebras](cstar-nuclearity.md)
- [Nuclearity and completely positive approximation](nuclear-cstar-cpap.md)
- [Spatial C*-tensor products](spatial-cstar-tensor-product.md)

## Further constructions and comparisons

- [Graded maximal C*-tensor products](graded-maximal-cstar-tensor-product.md)

### Spatial and maximal C-star tensor products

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

- Gerard J. Murphy, *C*-Algebras and Operator Theory*.
- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#c-star-tensor-scope).

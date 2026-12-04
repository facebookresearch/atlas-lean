# A field norm preserves congruence to one modulo an integer

Let $F$ be a number field, $z\in\mathcal O_F$, and $0\ne r\in\mathbb Z$. Then $N_{F/\mathbb Q}(1+rz)\in1+r\mathbb Z$.

## Proof sketch

Use the norm as the product over all embeddings into an algebraic closure of $\mathbb Q$. Expanding the product, $(N(1+rz)-1)/r$ is a sum of products of algebraic integers with integer coefficients, hence is integral over $\mathbb Z$. It is rational because the norm is rational. Integral elements of the fraction field of the integrally closed ring $\mathbb Z$ lie in $\mathbb Z$, proving the congruence.

## Depends on



## Proof depends on

- [A separable field norm is the product over embeddings](separable-field-norm-product.md)
- [The elements integral over a commutative ring form a subalgebra](../../../../integral-extensions/algebraic-integers-ring.md)
- [Integral elements lie in the normal base ring](../../../../integral-extensions/integral-closure-and-integrally-closed-rings/fraction-fields-and-integral-elements/integral-element-in-fraction-ring-image.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Norm-congruence step in Theorem3.2, printed p.73; this explicit proof avoids treating a localized S-integer congruence as an integral norm congruence.

# Matrix tests for the minimal operator-space tensor norm

For u∈M_n(E⊙F), its minimal operator-space tensor norm is the supremum of
||(phi⊗psi)_n(u)|| over completely contractive phi:E→M_k(C) and psi:F→M_l(C), with
arbitrary finite k,l.

## Proof sketch

Realize E,F faithfully on two Hilbert spaces. Finite compressions are completely
contractive and approximate the norm of every finite tensor on finite sums of elementary
Hilbert tensors, so their tests recover the spatial norm. Conversely the Paulsen-system
correspondence turns completely contractive matrix maps into UCP corner maps; the
minimal system tensor matrix tests bound each corner tensor test by the spatial norm.

## Depends on

- [Minimal operator-space tensor product](minimal-tensor-product.md)
- [Completely bounded linear maps](../matrix-norms-and-complete-boundedness/completely-bounded-map.md)

## Proof depends on

- [Complete contractivity and Paulsen-system positivity](../matrix-norms-and-complete-boundedness/paulsen-positivity-criterion.md)
- [Minimal operator-system tensor product](../../operator-systems/tensor-products-and-exactness/minimal-tensor-product.md)

## Sources

- Ali S. Kavruk, Vern I. Paulsen, Ivan G. Todorov and Mark Tomforde, Tensor products of operator systems, Journal of Functional Analysis 261 (2011), 267–299, DOI 10.1016/j.jfa.2011.03.014; arXiv:0910.2210 0910.2210v3 fixed author version — [checked edition](https://arxiv.org/pdf/0910.2210v3), Corollary 4.8, Theorem 4.4 and Proposition 3.6, minimal operator-space structure induced by Paulsen systems.

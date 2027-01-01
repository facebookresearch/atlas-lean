# Parseval frames of a finite-dimensional space compute Hilbert–Schmidt norms and traces

Let $E$ be a finite-dimensional complex inner product space and $(v_i)_{i\in I}$ a finite or countable Parseval frame of $E$: $\sum_i|\langle v_i,u\rangle|^2=\|u\|^2$ for every $u\in E$. Inner products are linear in the second argument. Then:

1. For every complex inner product space $G$ and linear map $K\colon E\to G$, $\sum_i\|Kv_i\|^2=\sum_k\|Ke_k\|^2$ for any orthonormal basis $(e_k)$ of $E$; this finite sum, which therefore does not depend on the basis, is the squared Hilbert–Schmidt norm $\|K\|_{\rm HS}^2$. In particular $\sum_i\|v_i\|^2=\dim E$.
2. For every linear $T\colon E\to E$, the series $\sum_i\langle v_i,Tv_i\rangle$ converges absolutely and equals $\operatorname{tr}T$.

## Depends on

- [Countable frame in a Hilbert space](../../harmonic-analysis/gabor-frames/hilbert-space-frame.md): Parseval frames.
- [Diagonal inner products sum to the trace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/trace-in-an-orthonormal-basis/diagonal-inner-products-sum-to-the-trace.md): the trace as a sum of diagonal inner products in an orthonormal basis.

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../orthonormal-basis-existence-finite-dimensional.md): orthonormal bases of $E$ and of the finite-dimensional range of $K$.
- [Parseval’s identity for a Hilbert basis](../orthogonal-systems-and-general-orthogonal-series/parseval-for-a-hilbert-basis.md): $\|w\|^2=\sum_j|\langle f_j,w\rangle|^2$ in an orthonormal basis, used for $Kv_i$ and $K^*f_j$.
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the adjoint $K^*$ of $K$ as a map into its finite-dimensional range.
- [Polarization identity for a real or complex inner product](../inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md): the polarized Parseval identity.
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|\langle v_i,Tv_i\rangle|\le\|T\|\,\|v_i\|^2$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.

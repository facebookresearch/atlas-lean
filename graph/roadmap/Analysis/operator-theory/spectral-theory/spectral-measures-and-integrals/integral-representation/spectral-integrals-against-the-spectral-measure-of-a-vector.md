# Squared norm of a bounded spectral integral on a vector

Let $P$ be a strongly countably additive [projection-valued measure](../projection-valued-measures.md) on a measurable space $X$, acting on a complex Hilbert space $\mathcal H$, with the inner product linear in the second argument. For $y\in\mathcal H$ let $\mu_y(B)=\langle y,P(B)y\rangle=\|P(B)y\|^2$, a finite measure on $X$ of total mass $\|y\|^2$. For a bounded measurable $\varphi\colon X\to\mathbb C$ let $\varphi(P)=\int\varphi\,dP$ be the bounded spectral integral. Then

$$
\|\varphi(P)y\|^2=\int_X|\varphi|^2\,d\mu_y .
$$

The formula $\langle y,\varphi(P)y\rangle=\int_X\varphi\,d\mu_y$ is the case of two equal vectors in the [scalar coefficient identity](../integral/inner-spectral-integral-apply.md), and the squared norm follows from it with the product and adjoint rules.

## Depends on

- [Projection-valued measures](../projection-valued-measures.md)
- [Scalar coefficient identity of the spectral integral](../integral/inner-spectral-integral-apply.md), for the bounded spectral integral

## Proof depends on

- [Scalar coefficient identity of the spectral integral](../integral/inner-spectral-integral-apply.md)
- [Product preservation by spectral integration](spectral-integral-mul.md)
- [Adjoint preservation by spectral integration](spectral-integral-star.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.

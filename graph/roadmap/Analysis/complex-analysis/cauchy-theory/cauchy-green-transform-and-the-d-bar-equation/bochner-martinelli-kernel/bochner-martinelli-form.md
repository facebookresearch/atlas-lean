# The Bochner–Martinelli differential form

Fix $n\ge1$ and $z\in\mathbb C^n$. For $\zeta\ne z$ let $A_k$ denote the wedge in the order

$$d\bar\zeta_1,\ d\zeta_1,\ldots,d\bar\zeta_n,\ d\zeta_n$$

with just $d\bar\zeta_k$ removed. In particular $d\zeta_k$ remains in its position. The Bochner–Martinelli kernel in the integration variable $\zeta$ is the complex $(n,n-1)$-form

$$\omega(\zeta,z)=\frac{(n-1)!}{(2\pi i)^n}\sum_{k=1}^n\frac{\bar\zeta_k-\bar z_k}{\|\zeta-z\|^{2n}}A_k,$$

where $\|\cdot\|$ is the Euclidean norm. The real orientation is $dx_1\wedge dy_1\wedge\cdots\wedge dx_n\wedge dy_n$ for $\zeta_j=x_j+i y_j$.

## Depends on

- [Form](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/form.md): use complex coefficients, or take real and imaginary parts of the alternating form.
- [Coordinate Wedge](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.1, kernel definition and orientation convention preceding and following Theorem 5.1.1, p. 157; bidegree convention in Definition 4.4.1, p. 138.

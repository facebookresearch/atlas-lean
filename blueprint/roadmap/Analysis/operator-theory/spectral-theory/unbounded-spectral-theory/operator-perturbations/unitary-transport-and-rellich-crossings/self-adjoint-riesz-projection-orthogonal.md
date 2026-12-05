# A real-centered Riesz circle of a self-adjoint operator gives an orthogonal projection

Let A be self-adjoint on a nonzero complex Hilbert space H. Let c∈R and r>0 with the circle Γ(c,r) contained in rho(A). Its Riesz projection P is orthogonal: P*=P and P^2=P.

## Proof sketch

Idempotency is the Riesz theorem. For w in rho(A), its conjugate is also in rho(A): this is automatic for real w and follows from the nonreal self-adjoint resolvent theorem otherwise. The self-adjoint inner-product identity, applied to u=R(w)x and v=R(conjugate w)y, proves R(w)*=R(conjugate w). Apply adjoint as a continuous real-linear map through the Bochner integral; it conjugates the scalar coefficients. Put k=1/(2pi i). For the real-centered circle gamma(t), conjugate gamma(t)=gamma(1-t) and conjugate gamma_prime(t)=-gamma_prime(1-t). Conjugating k gives the other minus sign, so P*=k integral_0^1 gamma_prime(1-t) R(gamma(1-t))dt. Affine interval scaling with c=-1,d=1 identifies this with P.

## Depends on

- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)
- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)
- [The adjoint of a partial linear map](../../../partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [The Riesz contour operator is a projection](../riesz-projections-and-eigenvalue-variation/riesz-projection-idempotent.md)
- [Nonreal resolvents of a self-adjoint operator](../../self-adjoint-nonreal-resolvent.md)
- [Banach circle-path and circle-integral comparison](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/banach-circle-path-integral-comparison.md)
- [A continuous linear map commutes with an interval Bochner integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/continuous-linear-map-interval-integral.md)
- [Affine scaling of an oriented interval integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/affine-scaling-of-an-interval-integral.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), V §3.5, equation (3.19), p. 273 (orthogonality of the projection for a contour symmetric about the real axis; a real-centered circle is the example given); see also VII §3.1, p. 386.

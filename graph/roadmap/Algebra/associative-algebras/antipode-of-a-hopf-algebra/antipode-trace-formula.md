# Dimension-series formula for the trace of the antipode

Let $k$ be a field of characteristic zero and $H=\bigoplus_{m\ge 0} H_m$ a connected graded Hopf algebra over $k$. Suppose that each $H_m$ is finite-dimensional over $k$. The degree-zero component is $k\cdot 1_H$, multiplication sends $H_pH_q$ into $H_{p+q}$, and the coproduct sends $H_m$ into the sum of the images of $H_p\otimes_k H_q$ for $p+q=m$ in $H\otimes_k H$.

Write $S_m:H_m\to H_m$ for the restriction of the antipode $S$, which preserves each component. With $h(t)=\sum_{m\ge 0}(\dim_k H_m)t^m$ the dimension series, the following equality holds in $k[[t]]$:

$$
\sum_{m\ge 0}\operatorname{tr}_k(S_m)t^m=\frac{h(t^2)}{h(t)}.
$$

The coefficient of $t^{2m}$ in $h(t^2)$ is $\dim_k H_m$ viewed in $k$, and every odd coefficient is zero. Division means multiplication by the formal inverse of $h(t)$, whose constant term is $1$. No convergence assumption is involved.

## Depends on

- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Connected graded Hopf algebra](unipotence-from-commuting-degree-one-elements/connected-graded-hopf-algebra.md): the internal algebra grading uses `GradedAlgebra` and the coproduct respects total degree.
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Dimension series of a connected graded Hopf algebra](dimension-series.md)
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md) and [invariance under semiconjugacy](../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md) for the trace of each restriction.
- [Units of the power series ring](../../../RingTheory/formal-power-series/units-order-and-completion/unit-criterion.md): `PowerSeries.isUnit_iff_constantCoeff` applies to $h$.

## Proof depends on

- [Adams trace series at indices one and minus one](adams-trace-series.md): the trace of the identity on each component is its dimension (`LinearMap.trace_id`), so $h_1=h$. The inverse convolution power gives the series $h_{-1}$ of the antipode.
- The product identity at $n=1$ is $h_1(t^2)=h_1(t)h_{-1}(t)$.

## Sources

- Marcelo Aguiar and Aaron Lauve, [*The characteristic polynomial of the Adams operators on graded connected Hopf algebras*](https://doi.org/10.2140/ant.2015.9.547), *Algebra & Number Theory* **9** (2015), no. 3, 547–583. Locators for [arXiv:1403.7584v2](https://arxiv.org/abs/1403.7584v2): ground field and convolution, p. 3; Adams operators, p. 4; convolution powers of the identity, §§1.1–1.2, pp. 3–4; inverse, §1.2, p. 4; grading and connectedness, §1.6, p. 7; finite-dimensional components, p. 9; trace series, pp. 13–14; Proposition 12, equation (27), at $n=1$, and Corollary 13, equation (28), with its proof, p. 14 (not read; unverified).
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `LinearMap.trace_id` for the identity trace, `PowerSeries.coeff_expand` for the substitution, and `PowerSeries.eq_mul_inv_iff_mul_eq` for division by a series with nonzero constant coefficient.

# Adams trace series at indices one and minus one

Let $k$ be a field of characteristic zero and $H=\bigoplus_{m\ge 0}H_m$ a connected graded Hopf algebra over $k$, with each $H_m$ finite-dimensional. Denote its multiplication, unit, comultiplication, counit and antipode by $\mu,\eta,\Delta,\varepsilon$ and $S$, respectively.

For $k$-linear endomorphisms $f,g$ of $H$, convolution is $f\star g=\mu\circ(f\otimes g)\circ\Delta$, with unit $\eta\circ\varepsilon$. The first convolution power of the identity is $\Psi_1=\mathrm{id}_H$ and its convolution inverse is $\Psi_{-1}=S$. Here the exponent $-1$ refers to convolution, not composition.

Both operators preserve each component. For $j\in\{1,-1\}$, their trace series in one formal variable are defined by

$$
h_j(t)=\sum_{m\ge 0}\operatorname{tr}_k\!\left(\Psi_j|_{H_m}:H_m\to H_m\right)t^m\in k[[t]].
$$

Each coefficient is the trace of a finite matrix in any basis of that component. No trace on the whole of $H$ is required.

## Depends on

- [Characteristic of a field](../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md)
- [Connected graded Hopf algebra](unipotence-from-commuting-degree-one-elements/connected-graded-hopf-algebra.md)
- [Linear map](../../modules/linear-map.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Trace of a square matrix](../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace.md) and [invariance under semiconjugacy](../../../LinearAlgebra/linear-maps-and-duality/similarity-invariants-of-linear-maps/trace-and-determinant/trace-eq-and-det-eq-of-semiconj.md) give the basis-independent interpretation of the trace.
- [Coefficient of a formal power series](../../polynomials/formal-power-series-in-one-variable/coefficient-of-a-formal-power-series.md)

## Sources

- Marcelo Aguiar and Aaron Lauve, [*The characteristic polynomial of the Adams operators on graded connected Hopf algebras*](https://doi.org/10.2140/ant.2015.9.547), *Algebra & Number Theory* **9** (2015), no. 3, 547–583. Locators for [arXiv:1403.7584v2](https://arxiv.org/abs/1403.7584v2): ground field and convolution, p. 3; Adams operators, p. 4; convolution powers of the identity, §§1.1–1.2, pp. 3–4; inverse, §1.2, p. 4; grading and connectedness, §1.6, p. 7; finite-dimensional components, p. 9; trace series, pp. 13–14 (not read; unverified).
- Mathlib at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `LinearMap.convMul_def` and `LinearMap.convOne_def` for convolution and its unit, `LinearMap.antipode_mul_id` and `LinearMap.id_mul_antipode` for the inverse, and `LinearMap.trace_eq_matrix_trace` for the matrix interpretation.

# Spectral measure of spatial parity on Euclidean space

On complex $L^2(\mathbb R^d)$ with Lebesgue measure, $d\ge1$, let $(\Pi u)(x)=u(-x)$. Then $\Pi$ is self-adjoint and its spectrum is $\{-1,1\}$. For a Borel set $E\subseteq\mathbb R$ its spectral projection is

$$
 (P_\Pi(E)u)(x)=\mathbf 1_E(1)\frac{u(x)+u(-x)}2+\mathbf 1_E(-1)\frac{u(x)-u(-x)}2\quad\text{almost everywhere}.
$$

Thus the two atoms project respectively onto the even functions at $+1$ and the odd functions at $-1$. A Borel set containing neither point gives zero, and a set containing both gives the identity.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): elements are complex square-integrable functions modulo almost-everywhere equality.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): Lebesgue measure on $\mathbb R^d$ is its $d$-fold product.
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): the spectral measure takes Borel sets to orthogonal projections and is countably additive in the strong operator topology.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $P_\Pi$ is the unique projection-valued measure on $\mathbb R$ with $\Pi=\int\lambda\,dP_\Pi(\lambda)$.

## Proof depends on

- [Haar measure of a dilate](../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md): at $r=-1$, reflection preserves Lebesgue measure on $\mathbb R^d$.
- [Continuous maps are Borel measurable](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md): the continuous reflection is Borel measurable.
- [Pullback by a measure-preserving map is an isometry on $L^p$](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/pullback-by-a-measure-preserving-map-is-an-isometry.md): $u\mapsto u(-\,\cdot)$ is a well-defined isometry of $L^2(\mathbb R^d)$.
- [Polarization identity for a real or complex inner product](../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-polarization-of-the-norm.md): an isometry preserves inner products.
- [Spectral resolution of a self-adjoint unitary](spectral-resolution-of-a-self-adjoint-unitary.md): the spectrum and the two atoms of a self-adjoint unitary.
- [Lebesgue measure of a half-open box](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md): finite positive measures for the indicator test functions.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the squared $L^2$ norms of the indicator test functions.

## Related topics

- [Even and odd projections in $L^2(\mathbb{R})$](../../../hilbert-spaces/hilbert-projection-theorem/even-and-odd-projections-on-the-real-line.md): the one-dimensional even and odd projections are the two atoms of this spectral resolution.

## Expansion

- Check the parity operator, its self-adjointness, spectrum and spectral measure against [Gerald Teschl, *Mathematical Methods in Quantum Mechanics* (§3.1, Problem 3.2, p. 111)][teschl2014mathematical].

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Problem 3.2, printed p. 111, for the parity operator on $L^2(\mathbb R^d)$; its self-adjointness, spectrum and spectral measure are posed there as an exercise. For the even projection on the line see §1.3, Problem 1.8, p. 51.

The main result is derived here.

[teschl2014mathematical]: https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123

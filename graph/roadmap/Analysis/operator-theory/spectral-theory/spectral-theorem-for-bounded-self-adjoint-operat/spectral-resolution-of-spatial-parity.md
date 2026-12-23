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

- [Projection onto the complementary orthogonal summand](../../../hilbert-spaces/hilbert-projection-theorem/projection-onto-the-complementary-summand.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Related topics

- [Even and odd projections in $L^2(\mathbb{R})$](../../../hilbert-spaces/hilbert-projection-theorem/even-and-odd-projections-on-the-real-line.md): the one-dimensional even and odd projections are the two atoms of this spectral resolution.

## Expansion

A good expansion links:

- A page stating that the reflection $x\mapsto-x$ preserves Lebesgue measure on $\mathbb R^d$.
- A page for the spectral resolution of a self-adjoint unitary $U$ ($U=U^*$, $U^2=I$): its spectrum lies in $\{-1,1\}$, and the atoms at $1$ and $-1$ are $(I+U)/2$ and $(I-U)/2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Problem 3.2, printed p. 111, for the parity operator on $L^2(\mathbb R^d)$; its self-adjointness, spectrum and spectral measure are posed there as an exercise. For the even projection on the line see §1.3, Problem 1.8, p. 51.

The main result is derived here.

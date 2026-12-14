# Spectral measure of spatial parity on Euclidean space

On complex $L^2(\mathbb R^d)$ with Lebesgue measure, $d\ge1$, let $(\Pi u)(x)=u(-x)$. Then $\Pi$ is self-adjoint and its spectrum is $\{-1,1\}$. For a Borel set $E\subseteq\mathbb R$ its spectral projection is

$$
 (P_\Pi(E)u)(x)=\mathbf 1_E(1)\frac{u(x)+u(-x)}2+\mathbf 1_E(-1)\frac{u(x)-u(-x)}2\quad\text{almost everywhere}.
$$

Thus the two atoms project respectively onto the even functions at $+1$ and the odd functions at $-1$. A Borel set containing neither point gives zero, and a set containing both gives the identity.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): elements are complex square-integrable functions modulo almost-everywhere equality. Central reflection preserves null sets, so the formula for $\Pi$ does not depend on the representative.
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): here the operator domain and adjoint domain are the whole Hilbert space.
- [Projection-valued measures on a Hilbert space](../projection-valued-measures.md): the spectral measure takes Borel sets to orthogonal projections and is countably additive in the strong operator topology.

## Proof depends on

- [Projection onto the complementary orthogonal summand](../../../hilbert-spaces/hilbert-projection-theorem/projection-onto-the-complementary-summand.md): reflection preserves Lebesgue measure: it carries coordinate rectangles to rectangles of the same volume, which determines the measure. Thus $\Pi$ is an isometry, and $\Pi^2=I$ gives $\Pi^*=\Pi^{-1}=\Pi$. The complementary orthogonal projections $(I+\Pi)/2$ and $(I-\Pi)/2$ have precisely the indicated ranges. Both ranges are nonzero: take the sum and difference of the indicators of a ball disjoint from its reflected ball. Hence both signs are eigenvalues. For $z\notin\{-1,1\}$ the bounded inverse of $\Pi-zI$ is $(\Pi+zI)/(1-z^2)$, so there is no other spectrum.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../unbounded-self-adjoint-and-trace-class-operators.md): assign to each Borel set the sum of the complementary projections labeled by the signs it contains. Orthogonality makes the assignment projection-valued, and in any disjoint sequence each atom occurs at most once, giving countable additivity. Integrating the spectral variable yields the even projection minus the odd projection, namely $\Pi$. Uniqueness of the spectral resolution therefore identifies this assignment with $P_\Pi$.

## Related topics

- [Even and odd projections in $L^2(\mathbb{R})$](../../../hilbert-spaces/hilbert-projection-theorem/even-and-odd-projections-on-the-real-line.md): the one-dimensional even and odd projections are the two atoms of this spectral resolution.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Problem 3.2, printed p. 111. Self-adjointness, spectrum and spectral measure of spatial parity are posed as an exercise in Problem 3.2. For the even projection on the line see §1.3, Problem 1.8, p. 51.

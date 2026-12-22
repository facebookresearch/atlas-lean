# Expectation of a state in a spectral subspace

Let $A$ be self-adjoint on a separable complex Hilbert space with spectral measure $P_A$. Let $S\subseteq\mathbb R$ be Borel. Suppose $\psi\in D(A)$ is a unit vector satisfying $P_A(S)\psi=\psi$, and put $\mu_\psi(B)=\langle\psi,P_A(B)\psi\rangle$. Then

$$\langle\psi,A\psi\rangle=\int_S t\,d\mu_\psi(t)\ \in\ \operatorname{conv}(S).$$

The convex hull here is the ordinary convex hull in $\mathbb R$, not its closure. The expectation need not be in $S$ itself if $S$ is not convex.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the operator-domain condition makes the vector expectation on the left meaningful, including for unbounded $A$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $P_A$ is the unique projection-valued measure on $\mathbb R$ with $A=\int t\,dP_A(t)$.
- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): the spectral projections multiply by intersection. The scalar measure of a unit vector has total mass one, and the range condition says that this mass is carried by $S$.

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): integrate the real identity function against the spectral measure. For a vector in the operator domain, bounded truncations converge on the vector and the scalar integral is absolutely convergent.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): if an endpoint of the convex hull is finite but not in the set, the distance from that endpoint is strictly positive almost everywhere for this probability measure. Its integral cannot vanish. This excludes a missing endpoint, not just points outside the closed hull.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=144), AMS Graduate Studies in Mathematics 157 (2014), §4.1, (4.1)–(4.2), pp. 131–132, especially (4.2) on p. 132. The domain and scalar-integral convention are Theorem 3.2, (3.29)–(3.30), p. 104, and the form versus operator domains are distinguished in (3.52)–(3.53), p. 109. The endpoint argument is an independent verification of the ordinary convex-hull assertion.

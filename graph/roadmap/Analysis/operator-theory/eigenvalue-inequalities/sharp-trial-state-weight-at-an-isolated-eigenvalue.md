# Sharp lower bound for the weight of a trial state at an isolated eigenvalue

Let $A$ be self-adjoint on a separable complex Hilbert space with spectral measure $P$. Suppose $E$ is an eigenvalue and $\sigma(A)\cap(a,b)=\{E\}$ for real $a<E<b$. Let $u\in D(A)$ be a unit vector with $s=\langle u,Au\rangle\in(a,b)$ and write $v=\|(A-sI)u\|^2$. Then

$$
 \|P(\{E\})u\|^2\ \ge\ \max\!\left\{0,\frac{(s-a)(b-s)-v}{(E-a)(b-E)}\right\}.
$$

This is the best possible lower bound using only $a,b,E,s,v$: for every tuple arising under these hypotheses, a diagonal self-adjoint matrix and unit trial vector with the **same** tuple attain it. In particular, when $v\ge(s-a)(b-s)$ these data do not guarantee any positive weight at $E$, even though $E$ is known to be an eigenvalue.

## Depends on

- [Spectrum and eigenvalues of a closed operator](trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Related topics

- [Temple's inequality for an isolated eigenvalue](trial-space-estimates-for-self-adjoint-operators/temple-inequality-for-an-isolated-eigenvalue.md): in the same setting, bounds the eigenvalue $E$ instead of the weight at $E$.
- [Residual bound on the angle to an eigenspace](../../numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/eigenvector-angle-residual-bound.md): bounds the angle using only separation from the remaining eigenvalues; it does not give the sharp lower bound on the weight stated here.

## Expansion

A good expansion links:

- a page stating that the spectral measure of a self-adjoint operator is concentrated on its spectrum;
- a page stating that for a unit vector $u\in D(A)$ the measure $B\mapsto\|P(B)u\|^2$ is a probability measure with first moment $\langle u,Au\rangle$ and second moment $\|Au\|^2$;
- a page describing the spectrum, eigenvalues and spectral projections of a diagonal self-adjoint matrix;
- a page on Lagrange interpolation of polynomials of degree at most $2$ at three distinct nodes;
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md), for the moment formulas.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=154), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.5, Theorem 4.16, (4.48)–(4.49), printed p. 142, for the setting: a self-adjoint operator, a unit trial vector in its domain with expectation $s$ and residual $(A-s)u$, and an eigenvalue that is the only point of the spectrum in an interval $(a,b)$ containing $s$. The main result is derived here.

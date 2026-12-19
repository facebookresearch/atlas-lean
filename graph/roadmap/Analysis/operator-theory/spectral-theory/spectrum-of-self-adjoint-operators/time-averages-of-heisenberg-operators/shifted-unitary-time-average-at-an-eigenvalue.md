# Shifted unitary time average at an eigenvalue

Let $\lambda$ be an eigenvalue of a self-adjoint operator $A$ on a separable complex Hilbert space. Denote by $P_A(\{\lambda\})$ the orthogonal projection onto its whole eigenspace. For each $v\in H$,

$$\lim_{T\to\infty}\frac1T\int_0^T e^{it(A-\lambda I)}v\,dt=P_A(\{\lambda\})v$$

in the Hilbert norm. The average acts on each vector separately; this does not assert convergence in operator norm.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in spectral coordinates, the vector average multiplies by $m_T(s)=T^{-1}\int_0^T e^{it(s-\lambda)}\,dt$. The squared norm of the error is the integral of $|m_T-1_{\{\lambda\}}|^2$ against the finite vector spectral measure.
- [Spectral integral of a characteristic function](../../spectral-measures-and-integrals/integral/spectral-integral-indicator.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the averaged scalar phase has modulus at most one, tends to zero away from $\lambda$, and equals one at $\lambda$; apply dominated convergence to its squared difference from the singleton indicator in the vector spectral measure. The squared error is bounded by $4$; this is convergence for each vector, not uniform convergence of the multipliers.

## Related topics

- [Mean ergodic theorem for measure-preserving flows](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/mean-ergodic-theorem-for-measure-preserving-flows.md): this averages a Koopman flow toward its invariant observables. Here the fixed vectors of the shifted unitary group are exactly the whole $\lambda$-eigenspace.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, last paragraph of the proof of Theorem 5.9 after (5.23), p. 154; bounded oscillatory time averages in the proof of Theorem 5.5, p. 150; §3.1, spectral integral norm identity (3.18), p. 102.

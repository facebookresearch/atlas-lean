# Strong limits of bounded continuous functions of the operators

Suppose $A_n\to A$ in the strong resolvent sense, with spectral union $\Sigma$ and subspace projections $Q_n$ as in the definition. For every bounded continuous $f:\Sigma\to\mathbb C$ and every $x\in H$,

$$\|f(A_n)Q_n x-f(A)x\|\longrightarrow 0.$$

No common limit of $f$ at the two ends of the real line is required in this strong convergence assertion.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Strong resolvent convergence on subspaces](strong-resolvent-convergence-on-subspaces.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the resolvent function and its conjugate supply the separating functions in the approximation step.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): bounded pointwise convergence applied to the scalar spectral integrals gives strong convergence of the cutoff operators at the limit operator.

## Expansion

Attach the resolvent-generated approximation and the compactly supported cutoff argument for bounded continuous tests in the proof of Theorem 6.31, pp. 179–180.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, strong-convergence clause of Theorem 6.31 and its proof, pp. 179–180; §3.1, Theorem 3.1, pp. 102–103, for bounded pointwise convergence under spectral integration.

# Trotter product formula for lower-semibounded operators

On a separable complex Hilbert space $H$, let $C$ be the sum of $A$ and $B$ on $D(A)\cap D(B)$. Assume that each of $A$, $B$ and $C$ is self-adjoint and bounded from below. For every $t\ge0$ and $x\in H$, the following limit holds in $H$-norm:

$$
\lim_{n\to\infty}\bigl(e^{-tA/n}e^{-tB/n}\bigr)^n x=e^{-tC}x.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Sum of two partially defined Hilbert-space operators](operator-sum-on-the-common-domain.md)
- [Lower bound for a symmetric Hilbert-space operator](lower-bound-of-a-symmetric-operator.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../unbounded-self-adjoint-and-trace-class-operators.md)
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-integration-against-a-pvm.md)
- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/uniform-boundedness-principle/uniform-boundedness-principle.md)
- [On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise](../../../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/equicontinuous-family-converges-uniformly-iff-pointwise.md)

## Expansion

Attach the telescoping estimate on the complete graph-norm domain, the right derivative and norm bounds for the lower-semibounded exponentials, and the passage to all vectors in the argument indicated before Theorem 5.12 (Teschl, §5.3, pp. 155–156).

## Related topics

- [Trotter product formula for unitary groups](trotter-product-for-unitary-groups.md) — the real-time unitary formula.
- [Trotter product formula](../../../../operator-algebras/exponential-limits-and-the-lie-trotter-formula/tendsto-trotter-product.md) — the normed-algebra formula.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.3, Theorem 5.12, (5.29), p. 156; §1.2, p. 48 (separability convention).

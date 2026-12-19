# The unitary exponential of a self-adjoint operator

Let $A$ be self-adjoint on a separable complex Hilbert space $H$. For real $t$, set $U(t)=e^{-itA}$ by spectral calculus. This family is a strongly continuous one-parameter unitary group. For $x\in H$, the difference quotient $(U(h)x-x)/h$ has a norm limit as $h\to0$ precisely when $x\in D(A)$; its limit there is $-iAx$. For every real $t$,

$$
U(t)D(A)=D(A),\qquad A U(t)x=U(t)Ax\quad(x\in D(A)).
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../unbounded-self-adjoint-and-trace-class-operators.md)
- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-integration-against-a-pvm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Self-adjoint operators have no proper symmetric extensions](../../../symmetric-and-closed-unbounded-operators/self-adjoint-operators-are-maximal.md)
- [Inner-product symmetry of a unitary group generator](symmetry-identity-for-a-unitary-group-generator.md)

## Expansion

The generator symmetry identity supplies the symmetry step in the converse domain inclusion: once the difference-quotient operator is shown to extend $A$, [maximality of self-adjoint operators](../../../symmetric-and-closed-unbounded-operators/self-adjoint-operators-are-maximal.md) identifies the two operators. It remains to attach the scalar bound $|e^{-ih\lambda}-1|\le |h\lambda|$ for real $h,\lambda$, used to dominate the forward difference quotients, and to record how the group law transports the derivative at zero to give domain invariance and commutation (Teschl, §5.1, proof of Theorem 5.1(ii)–(iii), p. 146).

## Related topics

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md) — unitarity for a Hermitian matrix Hamiltonian.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §5.1, Theorem 5.1(i)–(iii), pp. 145–146; §1.2, p. 48 (separability convention).

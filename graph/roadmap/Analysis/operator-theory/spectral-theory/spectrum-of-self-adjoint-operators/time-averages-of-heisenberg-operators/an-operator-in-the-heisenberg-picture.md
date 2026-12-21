# An operator in the Heisenberg picture

For a self-adjoint $A$ on a separable complex Hilbert space, put $U(t)=e^{-itA}$ using the spectral integral of $\lambda\mapsto e^{-it\lambda}$. For an operator $K$ with $D(A)\subseteq D(K)$, its Heisenberg evolution acts on $\psi\in D(A)$ by

$$K(t)\psi=U(-t)K U(t)\psi.$$

For $\psi\in D(A)$ the expression is defined because $U(t)D(A)=D(A)$ (Theorem 5.1(iii)). When $K$ is bounded on the whole Hilbert space the same formula is defined on every vector. The sign of the exponent on the left of $K$ is opposite to the sign in the state evolution $U(t)$.

## Depends on

- [The unitary exponential of a self-adjoint operator](../../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Related topics

- [Finite-range and exponentially decaying quantum lattice spin systems](../../../../../QuantumInformation/quantum-states-distances-and-entropy/lieb-robinson-bounds-and-area-laws/finite-range-quantum-lattice-spin-system.md): the same sign convention there is for a bounded finite-volume Hamiltonian and bounded spin observables.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=165), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.1, Theorem 5.1(i), (iii), pp. 145–146; §5.2, definition (5.21), (5.22) and domain convention, p. 153.

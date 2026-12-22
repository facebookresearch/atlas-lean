# Transporting the modulus by the polar partial isometry

Let $A$ be a closed densely defined operator on a separable complex Hilbert space. Write $A=U|A|$ for its polar decomposition, with $U$ zero on $\ker A$. The moduli are the nonnegative square roots $|A|=(A^*A)^{1/2}$ and $|A^*|=(AA^*)^{1/2}$.

The polar partial isometry carries the modulus of $A$ to that of its adjoint and its adjoint carries it back:

$$|A^*|=U|A|U^*,\qquad |A|=U^*|A^*|U.$$

In particular, the same $U$ gives the factorizations

$$A=|A^*|U,\qquad A^*=|A|U^*=U^*|A^*|.$$

The equalities are equalities of operators on their natural composition domains; neither boundedness of $A$ nor closedness of its range is assumed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the adjoint of a densely defined operator is determined by testing the inner-product pairing on its domain.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability is the standing hypothesis on the Hilbert space here.
- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the partial isometry is bounded, so its adjoint is defined on the entire space.
- [Polar decomposition of a closed densely defined operator](../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): the initial space of the partial isometry is the orthogonal complement of the kernel; its final space is the closure of the range. The modulus has the same domain as the original operator.
- [Closedness of the adjoint, and the closure as the double adjoint](adjoint-is-closed-and-closure-is-double-adjoint.md): $A^*$ is closed and densely defined with $A^{**}=A$, so $|A^*|=(AA^*)^{1/2}$ is defined.

## Proof depends on

- [Kernel of the adjoint of a densely defined operator](kernel-of-the-adjoint.md): the orthogonal complement of the final space is $\ker A^*$. The adjoint polar isometry vanishes there.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): take the nonnegative square root of $AA^*$. On the final space the square root is transported from $|A|$ on the initial space by the restricted unitary; it is zero on the complementary kernel.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), 2nd ed., AMS Graduate Studies in Mathematics 157, §4.3, (4.30)–(4.33), p. 138; Theorem 4.10, (4.35), its proof and Corollary 4.11, p. 139. Corollary 4.11 states the adjoint and transported-modulus formulas. The adjoint identity for a product with a bounded left factor, used in the proof of Theorem 4.10, is posed as an exercise in Problem 2.3, p. 76.

# Friedrichs extension of a semibounded symmetric operator

Let $A$ be a densely defined symmetric operator on a separable complex Hilbert space $H$: the adjoint $A^*$ agrees with $A$ on $D(A)$. Suppose $m\in\mathbb R$ satisfies $\langle u,Au\rangle\ge m\|u\|_H^2$ for all $u\in D(A)$. Let $V$ be the completion of $D(A)$ in the norm

$$
u\longmapsto\sqrt{\langle u,Au\rangle+(1-m)\|u\|_H^2},
$$

identified with its image in $H$. The restriction $A_F$ of $A^*$ to $D(A^*)\cap V$ is a self-adjoint extension of $A$ and satisfies $\langle u,A_Fu\rangle\ge m\|u\|_H^2$ on $D(A_F)$. Among all self-adjoint extensions of $A$, it is the unique one whose operator domain is contained in $V$.

## Depends on

- [Lower bound for a symmetric Hilbert-space operator](../unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Symmetric operator](../../../symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [The adjoint of a partial linear map](../adjoint-of-a-partial-linear-map.md)
- [Shifted norm of a semibounded Hermitian form](shifted-norm-of-a-semibounded-form.md)
- [The form completion of a nonnegative operator embeds in the Hilbert space](embedding-of-the-operator-form-completion.md)
- [Dom Restrict](../../../../../LinearAlgebra/linear-maps-and-duality/partial-semilinear-maps/dom-restrict.md)

## Proof depends on


- [Self-adjoint operators have no proper symmetric extensions](../../../symmetric-and-closed-unbounded-operators/self-adjoint-operators-are-maximal.md)
- [A densely defined operator is symmetric exactly when its quadratic form is real](../../../symmetric-and-closed-unbounded-operators/symmetric-iff-real-quadratic-form.md)
- [A nonnegative extension with surjective unit shift](nonnegative-extension-with-surjective-shift.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)
- [Surjectivity at conjugate shifts implies self-adjointness](surjective-shifts-imply-self-adjointness.md)

## Related topics

- [Representation of a densely defined closed nonnegative form](../../spectral-measures-and-integrals/closed-nonnegative-form-representation.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.3, (2.61), p. 79, and Theorem 2.13, (2.62), p. 80; §2.2, (2.18)–(2.20), p. 67 (symmetry, extension and adjoint); §1.2, p. 48 (standing separability convention).

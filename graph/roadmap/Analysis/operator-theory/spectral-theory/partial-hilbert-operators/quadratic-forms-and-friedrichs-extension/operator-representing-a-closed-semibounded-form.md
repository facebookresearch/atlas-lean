# Operator representing a closed semibounded form

Let $H$ be a separable complex Hilbert space with inner product linear in the second variable. Let $s$ be a Hermitian sesquilinear form on a dense linear subspace $V$ of $H$, conjugate-linear in the first variable. Suppose $q(u)=s(u,u)$ has a real lower bound $m$ in the sense that $q(u)\ge m\|u\|^2$ on $V$, and $V$ is complete in the shifted form norm $\|\cdot\|_{q,m}$.

There is a unique self-adjoint operator $A$ such that $Q(A)=V$ and $q_A=q$, where $Q(A)$ and $q_A$ denote the spectral form domain and quadratic form. Its domain and action are given by

$$
D(A)=\{v\in V:\exists w\in H,\ \forall u\in V,\ s(u,v)=\langle u,w\rangle\},
$$

and $Av$ is that unique representing vector $w$ for every $v\in D(A)$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined operators, their adjoints and self-adjointness](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Shifted norm of a semibounded Hermitian form](shifted-norm-of-a-semibounded-form.md)
- [Closability and closure of a semibounded quadratic form](closure-of-a-semibounded-form.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../spectral-measures-and-integrals/closed-nonnegative-form-representation.md)
- [Spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Polarization of a complex sesquilinear form](sesquilinear-diagonal-polarization.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §1.2, p. 48 (separability), §2.3, pp. 80–81, especially Theorem 2.14, (2.63), and §3.1, (3.52)–(3.53), p. 109.

# Spectral form domain as a shifted completion

Let $A$ be self-adjoint on a separable complex Hilbert space $H$ with inner product linear in the second argument. Let $m\in\mathbb R$ satisfy $\langle u,Au\rangle\ge m\|u\|_H^2$ for all $u\in D(A)$. Write $P_A$ for the spectral measure of $A$ and $\mu_u(S)=\langle u,P_A(S)u\rangle$ for Borel sets $S\subseteq\mathbb R$.

Taking limits in $H$ identifies the completion of $D(A)$ in the norm

$$
\|u\|_{A,m}=\sqrt{\langle u,Au\rangle+(1-m)\|u\|_H^2}
$$

with the spectral form domain

$$
Q(A)=D(|A|^{1/2})=\left\{u\in H:\int_{\mathbb R}|t|\,d\mu_u(t)<\infty\right\}.
$$

Under this identification the continuous extension in the shifted norm of $u\mapsto\langle u,Au\rangle$ is the spectral quadratic form $q_A(u)=\int_{\mathbb R}t\,d\mu_u(t)$ on $Q(A)$.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined operators, their adjoints and self-adjointness](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Lower bound for a symmetric operator](../unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Shifted norm of a semibounded Hermitian form](shifted-norm-of-a-semibounded-form.md)
- [Closability and closure of a semibounded quadratic form](closure-of-a-semibounded-form.md)
- [Continuity](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Embedding of the form completion of a nonnegative operator](embedding-of-the-operator-form-completion.md)
- [Spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

Treat the nonnegative shift and the first spectral moment separately. Identify the image of the completion by spectral truncation, including convergence in the shifted norm rather than just in the ambient space.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §2.3, (2.47)–(2.49), p. 77, and the paragraph after Theorem 2.13, p. 80; §3.1, Theorem 3.2, (3.29)–(3.33), p. 104, and Theorem 3.6 and (3.51)–(3.53), p. 109.

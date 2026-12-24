# Ambient boundedness of a closed form and its representing operator

Let $q$ be a densely defined, closed Hermitian quadratic form on a separable complex Hilbert space $H$, with domain $V$ and a real lower bound $m$ such that $q(u)\ge m\|u\|_H^2$ on $V$. Let $A$ be its self-adjoint representative: $V=Q(A)$ and $q=q_A$, the continuous extension in the shifted form norm of $u\mapsto\langle u,Au\rangle$ from $D(A)$.

There exists $C\ge0$ with $|q(u)|\le C\|u\|_H^2$ for all $u\in V$ if and only if $D(A)=H$ and $A$ is bounded in the norm of $H$. In this case

$$
\|q\|=\sup_{u\in V,\ \|u\|_H=1}|q(u)|=\|A\|,
$$

where $\|A\|$ is the operator norm. The supremum of the empty set of nonnegative values is taken to be zero.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined operators, their adjoints and self-adjointness](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Shifted norm of a semibounded Hermitian form](shifted-norm-of-a-semibounded-form.md)
- [Closability and closure of a semibounded quadratic form](closure-of-a-semibounded-form.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Spectral form domain as a shifted completion](spectral-form-domain-as-a-completion.md)
- [Operator representing a closed semibounded form](operator-representing-a-closed-semibounded-form.md)
- [Bounded Hermitian quadratic form and its norm](ambient-norm-bound-for-a-hermitian-form.md)
- [Bounded linear operator and operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Continuity](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Completion of a form bounded in the ambient norm](completion-of-an-ambient-bounded-form.md)
- [Polarization of a complex sesquilinear form](sesquilinear-diagonal-polarization.md)
- [Parallelogram law for the diagonal of a sesquilinear form](sesquilinear-diagonal-parallelogram.md)
- [Norm bound from the diagonal of a sesquilinear form](norm-bound-from-a-sesquilinear-diagonal.md)
- [Riesz representation for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Hellinger–Toeplitz continuity theorem](hellinger-toeplitz-continuity.md)
- [Boundedness and continuity of linear maps](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-iff-continuous.md)
- [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Parallelogram law for an inner-product norm](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/jordan-von-neumann-characterization.md)
- [Numerical radius of a self-adjoint operator](../../numerical-range-and-numerical-radius/numerical-radius-eq-norm-of-is-self-adjo.md)

## Related topics

- [Numerical radius](../../numerical-range-and-numerical-radius/numerical-radius.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §1.2, p. 48 (separability); §2.3, Theorem 2.14, (2.63), p. 81 (the representing operator and its domain); §2.3, (2.66), the paragraph after it, and Lemma 2.15, (2.67), p. 82 (the form norm, $H_q=H$ in the bounded case, the criterion and the norm equality); §1.3, Corollary 1.9, (1.31)–(1.32), pp. 50–51, with §0.3, Problems 0.22–0.23, pp. 25–26 (a bounded form on $H$ is represented by an everywhere-defined bounded operator, which gives $D(A)=H$); §2.2, Theorem 2.10, p. 76 (Hellinger–Toeplitz).

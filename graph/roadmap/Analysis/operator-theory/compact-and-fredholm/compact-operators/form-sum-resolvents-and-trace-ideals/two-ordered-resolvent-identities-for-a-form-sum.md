# Two ordered resolvent identities for a form sum

Let $A\ge\gamma I$ and $B$ be self-adjoint on a separable complex Hilbert space. Write $Q(A)=D((A-\gamma I)^{1/2})$, $D=|B|^{1/2}$ and $J=\operatorname{sgn}(B)$ (zero on the kernel). On $Q(B)=D(D)$ the perturbing form is $q_B(v,u)=\langle Dv,JDu\rangle$, with the inner product linear in $u$. Assume $Q(A)\subseteq Q(B)$ and $q_A+q_B$ is closed and bounded below on $Q(A)$, where $q_A$ is the form of $A$. Denote its associated operator by $S$ and set $R_T(z)=(T-zI)^{-1}$. For every $z\in\rho(A)\cap\rho(S)$,

$$\begin{aligned}R_S(z)-R_A(z)&=-\bigl(DR_S(\bar z)\bigr)^*JDR_A(z)\\&=-\bigl(DR_A(\bar z)\bigr)^*JDR_S(z).\end{aligned}$$

The adjoints here are of bounded compositions on the whole Hilbert space. There is no assumption that $B R_A(z)$ is defined on the whole space or that $S$ is the algebraic sum on $D(A)\cap D(B)$.

## Depends on

- [The adjoint of a partial linear map](../../../spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md)
- [Closedness of a partial linear map](../../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Polar decomposition of a closed densely defined operator](../../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Representation of a densely defined closed nonnegative form](../../../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)

## Proof depends on

- [Operator representing a closed semibounded form](../../../spectral-theory/partial-hilbert-operators/quadratic-forms-and-friedrichs-extension/operator-representing-a-closed-semibounded-form.md): the pairing of a self-adjoint operator with its form.
- [Closed graph theorem](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/closed-graph-theorem.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=190), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, Lemma 6.30, (6.48), p. 178; the signed factor of the form in (6.46), p. 177, and the form convention in §2.3.

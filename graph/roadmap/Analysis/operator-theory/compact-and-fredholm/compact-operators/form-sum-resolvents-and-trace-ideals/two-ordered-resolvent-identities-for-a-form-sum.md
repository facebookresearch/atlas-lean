# Two ordered resolvent identities for a form sum

Let $A\ge\gamma I$ and $B$ be self-adjoint on a separable complex Hilbert space. Write $Q(A)=D((A-\gamma I)^{1/2})$, $D=|B|^{1/2}$ and $J=\operatorname{sgn}(B)$ (zero on the kernel). On $Q(B)=D(D)$ the perturbing form is $q_B(v,u)=\langle Dv,JDu\rangle$, with the inner product linear in $u$. Assume $Q(A)\subseteq Q(B)$ and $q_A+q_B$ is closed and bounded below on $Q(A)$, where $q_A$ is the form of $A$. Denote its associated operator by $S$ and set $R_T(z)=(T-zI)^{-1}$. For every $z\in\rho(A)\cap\rho(S)$,

$$\begin{aligned}R_S(z)-R_A(z)&=-\bigl(DR_S(\bar z)\bigr)^*JDR_A(z)\\&=-\bigl(DR_A(\bar z)\bigr)^*JDR_S(z).\end{aligned}$$

The adjoints here are of bounded compositions on the whole Hilbert space. There is no assumption that $B R_A(z)$ is defined on the whole space or that $S$ is the algebraic sum on $D(A)\cap D(B)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Polar decomposition of a closed densely defined operator](../../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Representation of a densely defined closed nonnegative form](../../../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)

## Proof depends on

- [Representation of a densely defined closed nonnegative form](../../../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift each semibounded form by a sufficiently large real multiple of the inner product to use the nonnegative representation. Test the difference against arbitrary vectors using $R_S(\bar z)$ in the first slot and $R_A(z)$ in the second. Subtracting the two shifted form pairings leaves $-q_B$; interchanging the slots via adjoints at the conjugate parameter gives the other ordering.

## Expansion

Attach the closed graph theorem (Theorem 2.9, p. 75) for the everywhere-defined compositions of the closed operator $D$ with each bounded resolvent, and the operator–form pairing for the shifted closed forms in the proof of (6.48), p. 178.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=190), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, Lemma 6.30, (6.48), p. 178; the signed factor of the form in (6.46), p. 177, and the form convention in §2.3.

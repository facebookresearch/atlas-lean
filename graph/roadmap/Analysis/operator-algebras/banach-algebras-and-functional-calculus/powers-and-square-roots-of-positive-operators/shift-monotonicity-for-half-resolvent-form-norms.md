# Norm of a Hermitian form between two resolvent square roots

Let $A\ge\gamma I$ be self-adjoint on a separable complex Hilbert space, set $Q=D((A-\gamma I)^{1/2})$, and let $q$ be a Hermitian form whose domain contains $Q$. Write $q[u]=q(u,u)$. Suppose $a,b\ge0$ satisfy

$$
|q[u]|\le a\|(A-\gamma I)^{1/2}u\|^2+b\|u\|^2\qquad(u\in Q).
$$

For $\lambda>-\gamma$ set $S_\lambda=(A+\lambda I)^{-1/2}$. Let $C_q(\lambda)$ be the bounded self-adjoint operator representing the form $(v,w)\mapsto q(S_\lambda v,S_\lambda w)$. Then

$$
\|C_q(\lambda)\|\le\max\!\left\{a,\frac{b}{\lambda+\gamma}\right\}.
$$

This norm is nonincreasing in $\lambda$. As $\lambda\to+\infty$ it tends to the relative form bound of $q$, namely the infimum of all admissible $a$ when $b$ is allowed to vary.

## Depends on

- [Lower bound for a symmetric Hilbert-space operator](../../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/lower-bound-of-a-symmetric-operator.md): $\gamma$ is a lower bound for $A$, not necessarily its spectral minimum. The shift condition makes $A+\lambda I$ strictly positive.
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): the nonnegative form of $A-\gamma I$ has domain $Q$ and value $\|(A-\gamma I)^{1/2}u\|^2$. It is the reference form in the displayed inequality; the perturbation $q$ need not be nonnegative or closed.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): defines the square roots $(A-\gamma I)^{1/2}$ and $S_\lambda$ in the statement. By the spectral calculus $S_\lambda$ maps the whole Hilbert space bijectively onto $Q$. Writing $u=S_\lambda v$ and $E(u)=\|(A-\gamma I)^{1/2}u\|^2$ gives $\|v\|^2=E(u)+(\lambda+\gamma)\|u\|^2$. Thus $|q[S_\lambda v]|\le\max\{a,b/(\lambda+\gamma)\}\|v\|^2$.
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): defines the representing operator $C_q(\lambda)$ in the statement. Polarization of the bounded Hermitian diagonal gives a bounded sesquilinear form on the Hilbert space; Riesz representation gives its unique bounded operator, and the Hermitian symmetry makes that operator self-adjoint.

## Proof depends on

- [Numerical radius of a self-adjoint operator](../../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-radius-eq-norm-of-is-self-adjo.md): the norm is the supremum of the absolute quadratic form on unit vectors. On a nonzero space this is the supremum over $0\ne u\in Q$ of $|q[u]|/(E(u)+(\lambda+\gamma)\|u\|^2)$. Each quotient is nonincreasing in $\lambda$, proving monotonicity as well as the bound. For fixed $\lambda$, its norm $c$ gives an admissible pair $(c,c(\lambda+\gamma))$, so it is at least the infimum of the admissible leading constants. Conversely the displayed bound gives a limit at most every admissible $a$, proving equality. On the zero space both sides vanish.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), AMS Graduate Studies in Mathematics 157 (2014), §6.5, Problem 6.18, printed p. 179. The bound at every shift and its monotonicity are posed as an exercise in Problem 6.18. See (6.41), p. 174, for the relative form bound, and Theorem 6.25, (6.42)–(6.43), p. 176, for the representing operator and the limit of its norm.

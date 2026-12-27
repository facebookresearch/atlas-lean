# One free resolvent factor for compact and trace-class tests

Let $A\ge\gamma I$ and $B$ be self-adjoint on a separable complex Hilbert space. Set $D=|B|^{1/2}$, $J=\operatorname{sgn}(B)$ (zero on the kernel), $Q=D((A-\gamma I)^{1/2})$ and suppose $Q\subseteq D(D)$. Suppose, for some $0\le a<1$ and $b\ge0$,

$$|\langle Du,JDu\rangle|\le a\|(A-\gamma I)^{1/2}u\|^2+b\|u\|^2,\qquad u\in Q.$$

Let $q_B(v,u)=\langle Dv,JDu\rangle$ on $D(D)$, with the inner product linear in $u$, let $q_A$ be the form of $A$ on $Q$, and let $S$ be the self-adjoint operator of the form sum $q_A+q_B$ on $Q$. At a common resolvent point $z$, write $R_T(z)=(T-zI)^{-1}$. If $DR_A(z)$ is compact, $R_S(z)-R_A(z)$ is compact. If $DR_A(z)$ is Hilbert–Schmidt, $R_S(z)-R_A(z)$ is trace class. Here Hilbert–Schmidt means that the sum of the squared output norms on an orthonormal basis is finite. The tested factor uses the **full** resolvent, not its square root.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Polar decomposition of a closed densely defined operator](../../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../spectral-theory/trace-class-and-traces/trace-class-operators.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Representation of a densely defined closed nonnegative form](../../../spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md)

## Proof depends on

- [Two ordered resolvent identities for a form sum](two-ordered-resolvent-identities-for-a-form-sum.md): the first ordered formula already proves the compact implication. For trace class a second Hilbert–Schmidt factor is needed; boundedness of the perturbed factor alone proves no such implication.
- [Compact operators as a closed star ideal](../../calkin/compact-endomorphism-closed-star-ideal.md): left and right multiplication by bounded factors preserves compactness.
- [The trace-class ideal and its basis-independent cyclic trace](../../../spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md): at a sufficiently negative real point the proof factors the difference as $-(DR_A)^*M JDR_A$ with bounded middle operator $M$. Once the product of the two Hilbert–Schmidt factors has given trace class there, the bounded-factor resolvent identity preserves this class at the original point.

## Expansion

Attach the KLMN form-sum and negative-parameter form resolvent formula (Theorems 6.24–6.25, pp. 175–176), the Hilbert–Schmidt ideal and product criterion (Corollary 6.13 and Lemma 6.14, p. 167), and the bounded-factor change of resolvent point on p. 172.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=190), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.5, relative form bound (6.41), p. 174, Theorem 6.24, p. 175, and Lemma 6.29 and proof, p. 178; Corollary 6.13 and Lemma 6.14, p. 167; change of point in the proof of Lemma 6.21, p. 172.

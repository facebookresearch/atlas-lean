# Spectral projection and form of a shifted square

Let $A$ be self-adjoint on a separable complex Hilbert space $H$ and denote its spectral projection on a Borel set $S$ by $P_A(S)$. Fix real numbers $m$ and $h>0$, and let $B=(A-m)^2$, defined by the functional calculus of $A$. Then

$$P_B([0,h^2))=P_A((m-h,m+h)),$$

and for every $u$ in the operator domain $D(A)$ the [quadratic form](spectral-form-domain-of-a-self-adjoint-operator.md) of $B$ at $u$ is finite and equals $\|Au-mu\|^2$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](spectral-form-domain-of-a-self-adjoint-operator.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

- Prove that for a real Borel function $f$ the spectral projections of $f(A)$ are $P_{f(A)}(\Omega)=P_A(f^{-1}(\Omega))$ (Teschl, 2014, §3.2, (3.69), p. 113).
- Prove that $\|P_A(f)\psi\|^2=\int|f|^2\,d\mu_\psi$ and $\langle\psi,P_A(f)\psi\rangle=\int f\,d\mu_\psi$ for $\psi$ in the domain of $P_A(f)$ (Teschl, 2014, §3.1, Theorem 3.2, (3.30), p. 104).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §4.5, proof of Theorem 4.15(ii), p. 142; §3.1, Theorem 3.2, (3.30), p. 104; §3.2, (3.69), p. 113. The standing separability convention is in §1.2, p. 48.

# Resolvent of a self-adjoint operator after a rank-one perturbation

Let $A$ be self-adjoint on a complex Hilbert space $H$ with inner product linear in the second variable. For $\psi\in H$ and $\alpha\in\mathbb R$, define $A_\alpha u=Au+\alpha\langle\psi,u\rangle\psi$ on $D(A_\alpha)=D(A)$. Fix $z\in\rho(A)$, write $R=(A-zI)^{-1}$, and set $d=1+\alpha\langle\psi,R\psi\rangle$. Then $z\in\rho(A_\alpha)$ precisely when $d\ne0$. In that case, for every $h\in H$,

$$(A_\alpha-zI)^{-1}h=Rh-\frac{\alpha}{d}\,\langle\psi,Rh\rangle R\psi.$$

Here a resolvent is a bounded inverse on $H$ of the shifted operator from its domain onto $H$. The criterion tests only parameters already in $\rho(A)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the domain of the original operator is retained when adding this everywhere-defined bounded term.
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent sets $\rho(A)$ and $\rho(A_\alpha)$.

## Proof depends on

- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md)

## Related topics

- [Woodbury identity for positive definite matrices](../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md): an inverse-update identity for positive definite real matrices.

## Expansion

A good expansion links:

- a page for the fact that a closed operator plus an everywhere-defined bounded operator, on the same domain, is closed;
- a page for the factorisation $A_\alpha-zI=(I+\alpha Q)(A-zI)$ on $D(A)$, where $Qh=\langle\psi,Rh\rangle\psi$;
- a page for the inverse of $I+\alpha Q$ for a rank-one operator $Q$ with $Q^2=\beta Q$: it is $I-\frac{\alpha}{1+\alpha\beta}Q$ when $1+\alpha\beta\ne0$, and $I+\alpha Q$ has a nonzero kernel when $1+\alpha\beta=0$ and $Q\ne0$;
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) and [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.4, p. 160, for the rank-one perturbation $A+\alpha\langle\psi,\cdot\rangle\psi$, whose resolvent the book poses as an exercise; (2.69)–(2.71), p. 83, for the resolvent convention.

- B. Simon, *Spectral analysis of rank one perturbations and applications*, CRM Proc. Lecture Notes 8 (1995), 109–149; author’s preprint mp_arc 94-91, §I.2, (I.12)–(I.15). The rank-one resolvent formula and its scalar denominator are given there with a nonnegative unperturbed operator.

The extension to self-adjoint operators not bounded below and the exact test for the perturbed resolvent set at a point of the original resolvent set are derived here.

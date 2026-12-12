# Resolvent of a self-adjoint operator after a rank-one perturbation

Let $A$ be self-adjoint on a complex Hilbert space $H$ with inner product linear in the second variable. For $\psi\in H$ and $\alpha\in\mathbb R$, define $A_\alpha u=Au+\alpha\langle\psi,u\rangle\psi$ on $D(A_\alpha)=D(A)$. Fix $z\in\rho(A)$, write $R=(A-zI)^{-1}$, and set $d=1+\alpha\langle\psi,R\psi\rangle$. Then $z\in\rho(A_\alpha)$ precisely when $d\ne0$. In that case, for every $h\in H$,

$$(A_\alpha-zI)^{-1}h=Rh-\frac{\alpha}{d}\,\langle\psi,Rh\rangle R\psi.$$

Here a resolvent is a bounded inverse on $H$ of the shifted operator from its domain onto $H$. The criterion tests only parameters already in $\rho(A)$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the domain of the original operator is retained when adding this everywhere-defined bounded term.

## Proof depends on

- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md): let $Qh=\langle\psi,Rh\rangle\psi$, so $Q^2=\langle\psi,R\psi\rangle Q$. On $D(A)$ factor $A_\alpha-zI=(I+\alpha Q)(A-zI)$. If $d\ne0$, multiplication on either side shows $(I+\alpha Q)^{-1}=I-\alpha Q/d$. Applying $R$ after this inverse gives the formula and puts its output in $D(A)$. If $d=0$, then $\psi\ne0$ and $(I+\alpha Q)\psi=0$, so $(A_\alpha-zI)R\psi=0$ with $R\psi\ne0$.

## Related topics

- [Woodbury identity for positive definite matrices](../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md): an inverse-update identity for positive definite real matrices.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), AMS Graduate Studies in Mathematics 157 (2014), §6.1, Problem 6.4, p. 160. Computing the perturbed resolvent is posed as an exercise in that problem, whose hint is the inverse of an identity plus a rank-one map. The unperturbed resolvent convention is (2.69)–(2.71), p. 83.

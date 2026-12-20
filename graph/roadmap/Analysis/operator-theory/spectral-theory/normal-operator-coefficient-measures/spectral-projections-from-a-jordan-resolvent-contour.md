# A Jordan contour integral of the resolvent selects a spectral projection

Let $A$ be a self-adjoint operator on a complex Hilbert space and $P_A$ its spectral measure. Let $\Gamma$ be a positively oriented $C^1$ Jordan contour lying entirely in the resolvent set $\rho(A)$ of $A$. Put $\Omega=\operatorname{int}(\Gamma)\cap\mathbb R$, where the interior means the bounded component of the complement of the contour. Positive orientation means that the winding number $\frac{1}{2\pi i}\oint_\Gamma\frac{dz}{z-w}$ equals $1$ at every point $w$ of the interior. With the convention $R_A(z)=(A-zI)^{-1}$, one has

$$P_A(\Omega)=-\frac{1}{2\pi i}\oint_\Gamma R_A(z)\,dz.$$

The integral is taken in the norm of the bounded operators. The spectrum enclosed by the contour need not consist of eigenvalues.

## Depends on

- [Jordan curves in the plane](../../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Jordan curve separation](../../../../Topology/not-yet-classified/jordan-curve-separation.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md)
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)

## Expansion

A good expansion links:

- a page stating that the spectral measure of a self-adjoint operator is supported on its spectrum, and that the bounded Borel calculus obeys $\|g(A)\|\le\sup_{\sigma(A)}|g|$;
- a page stating that the resolvent $R_A(z)$ is the function $\lambda\mapsto(\lambda-z)^{-1}$ of $A$ in this calculus, for $z\in\rho(A)$;
- a page on the Riemann integral of a continuous function on an interval with values in a Banach space, and the norm convergence of its Riemann sums;
- a page on integration in the spectral calculus (Teschl, Lemma 4.1, (4.16), pp. 133–134).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=147), AMS Graduate Studies in Mathematics 157 (2014), for the resolvent convention $R_A(z)=(A-zI)^{-1}$, (2.71), p. 83. Its §4.1, Problem 4.1, printed p. 135, poses a related exercise in another normalization. The main result is derived here.

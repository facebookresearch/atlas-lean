# A Jordan contour integral of the resolvent selects a spectral projection

Let $A$ be a self-adjoint operator on a complex Hilbert space and $P_A$ its spectral measure. Let $\Gamma$ be a positively oriented $C^1$ Jordan contour lying entirely in the resolvent set of $A$. Put $\Omega=\operatorname{int}(\Gamma)\cap\mathbb R$, where the interior means the bounded component of the complement of the contour. With the convention $R_A(z)=(A-zI)^{-1}$, one has

$$P_A(\Omega)=-\frac{1}{2\pi i}\oint_\Gamma R_A(z)\,dz.$$

The integral is taken in the norm of the bounded operators. The spectrum enclosed by the contour need not consist of eigenvalues.

## Depends on

- [Jordan curves in the plane](../../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md): the contour traverses a simple closed curve once, with winding number one in the bounded complementary component.
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness includes equality of operator domains. At a resolvent point the shift $A-zI$ maps $D(A)$ bijectively onto the Hilbert space with bounded inverse.
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/projection-valued-measures.md): $P_A(\Omega)$ is the orthogonal projection assigned to the Borel set $\Omega$, not a sum over an assumed eigenbasis.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral calculus sends the bounded function $\lambda\mapsto(\lambda-z)^{-1}$ on $\sigma(A)$ to $R_A(z)$, and an indicator function to the corresponding spectral projection.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): the compact contour has positive distance $\delta$ from the closed spectrum. Along a $C^1$ parametrization $z=\gamma(t)$, the kernels $\gamma^\prime(t)/(\lambda-\gamma(t))$ vary continuously in the supremum norm over $\lambda\in\sigma(A)$: use $|\lambda-\gamma(t)|\ge\delta$ for each reciprocal and the difference-of-reciprocals identity. The scalar contour Riemann sums therefore converge uniformly on the spectrum. Applying the bounded spectral calculus to these sums (its operator norm bound is the scalar supremum norm) gives the operator-norm integral of the resolvent.
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): for fixed $\lambda\in\sigma(A)\subseteq\mathbb R$, the scalar integrand $(\lambda-z)^{-1}$ has residue $-1$ at $z=\lambda$. Its positively oriented integral is $-2\pi i$ for $\lambda$ inside and zero for $\lambda$ outside. No spectral point lies on the contour. The normalized integral is thus the indicator of $\Omega$ on the spectrum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=147), AMS Graduate Studies in Mathematics 157 (2014), §4.1, Problem 4.1, printed p. 135. Recovering the spectral projection by a Jordan resolvent contour is posed as an exercise in Problem 4.1. The resolvent convention is (2.71), p. 83; integration in the spectral calculus is Lemma 4.1, (4.16), pp. 133–134. The normalization here is for the ordinary positively oriented contour integral.

# Real solutions from a nonreal eigenmode

Let $A$ be a constant real $n\times n$ matrix. Suppose $Av=\lambda v$ for $v\in\mathbb C^n\setminus\{0\}$ and $\lambda=a+ib$, where $a,b\in\mathbb R$ and $b\ne0$. Then $A\bar v=\bar\lambda\bar v$. The real and imaginary parts of $z(t)=e^{\lambda t}v$, taken coordinate by coordinate, are linearly independent real solutions of $x'=Ax$. Writing $v=p+iq$ with $p,q\in\mathbb R^n$, they are

$$u(t)=e^{at}\bigl(p\cos(bt)-q\sin(bt)\bigr),\qquad w(t)=e^{at}\bigl(p\sin(bt)+q\cos(bt)\bigr).$$

For $n=2$, every real solution is $C u+D w$ for real constants $C,D$.

## Depends on

- [Homogeneous first-order system with constant matrix coefficients](../homogeneous-system-with-a-constant-coefficient-matrix.md)
- [Matrix Operator](../../linear-systems-and-fundamental-matrices/matrix-operator.md): the real coefficient matrix acts on column vectors; on complex columns the same real entries are used.
- [Eigenvector of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Exp Solution](../../stability-and-bifurcation/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md): the complex exponential path before taking its real and imaginary parts.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): independence of the two real functions is over the real scalars.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): time is real for both the complex and real solutions.

## Proof depends on

- [Independence of eigenvectors for injectively indexed eigenvalues](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/independence-of-eigenvectors-for-injectively-indexed-eigenvalues.md): use the two distinct eigenvalues $\lambda,\bar\lambda$ of the complexified matrix.
- [Superposition and spanning for a homogeneous linear system](../superposition-and-spanning-for-a-homogeneous-linear-system.md): the two independent real solutions span the planar solution space.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating the exponential mode brings down its eigenvalue.
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): split off $e^{at}$.
- [Identities of planar rotation matrices](../../../../LinearAlgebra/special-matrices/rotation-matrices/rotation-matrix-identities.md): multiplication by $e^{ibt}$ supplies the sine and cosine terms in the displayed pair.

## Related topics

- [Complex eigenvalues of a planar matrix with negative discriminant](../../linear-systems-and-fundamental-matrices/spectrum-eq-conj-pair.md): this determines the two spectral values, not the two real solution functions.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12 (11 December 2026), §3.4.3, pp. 143 to 145 (conjugation and the real and imaginary parts on p. 144, Theorem 3.4.2 and the planar general solution on p. 145); §3.3, Theorem 3.3.1 and (3.2), p. 137 (spanning); §2.2.2, Theorem 2.2.2, p. 87 (Euler’s formula).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Module.End.eigenvectors_linearIndependent'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L744) (independence of the eigenvectors for $\lambda$ and $\bar\lambda$).

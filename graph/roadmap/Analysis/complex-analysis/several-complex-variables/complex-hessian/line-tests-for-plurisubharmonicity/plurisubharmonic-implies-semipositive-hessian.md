# A C² plurisubharmonic function has semipositive complex Hessian

Suppose $U\subseteq\mathbb C^n$ is open and $u:U\to\mathbb R$ is $C^2$ in real coordinates. If $u$ is plurisubharmonic, then for every $p\in U$ the Hermitian matrix

$$H(p)_{jk}=\frac{\partial^2u}{\partial\bar z_j\,\partial z_k}(p)$$

is positive semidefinite.

## Depends on

- [Plurisubharmonicity on an open set by restriction to complex lines](plurisubharmonic-on-an-open-set.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex Hessian](../complex-hessian.md): Lebl orders the rows by the barred index and the columns by the unbarred index.
- [Is Semipositive Hessian](../../../../../AlgebraicGeometry/not-yet-classified/hermitian-local-chern-models/is-semipositive-hessian.md): nonnegative Hermitian quadratic form at every point.

## Proof depends on

- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): a Hermitian matrix is normal, so a unitary change of coordinates can isolate a negative eigenvalue on a diagonal.
- [Subharmonic functions with second partial derivatives have nonnegative Laplacian](../../../../potential-theory/subharmonic-functions/saks184-subharmonic-laplacian-nonneg.md): the corresponding plane-wide result identifies the obstruction of a negative Laplacian; here a local version on a coordinate slice is needed.

## Expansion

Attach the local subharmonic-to-nonnegative-Laplacian implication of Proposition 2.4.6, whose proof is posed as an exercise in Exercise 2.4.14, p. 82, and the affine Hessian change used in Proposition 2.4.9, p. 85.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.4, Proposition 2.4.9, p. 85, and the local one-variable criterion, Proposition 2.4.6, p. 82; the proof of its subharmonic-to-nonnegative-Laplacian direction is posed as an exercise in Exercise 2.4.14.

# A C² plurisubharmonic function has semipositive complex Hessian

Suppose $U\subseteq\mathbb C^n$ is open and $u:U\to\mathbb R$ is $C^2$ in real coordinates. If $u$ is plurisubharmonic, then for every $p\in U$ the Hermitian matrix

$$H(p)_{jk}=\frac{\partial^2u}{\partial\bar z_j\,\partial z_k}(p)$$

is positive semidefinite.

## Depends on

- [Plurisubharmonicity on an open set by restriction to complex lines](plurisubharmonic-on-an-open-set.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex Hessian](../complex-hessian.md): Lebl orders the rows by the barred index and the columns by the unbarred index.
- [Is Semipositive Hessian](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/model-metrics-and-local-chern-currents/hermitian-local-chern-models/is-semipositive-hessian.md): nonnegative Hermitian quadratic form at every point.

## Proof depends on

- [The Laplacian is nonpositive at an interior maximum](../../../../potential-theory/maximum-principle-for-harmonic-functions/laplacian-nonpos-of-is-local-max.md): excludes a positive interior maximum with strictly positive Laplacian.
- [Poisson Extension specification](../../../../potential-theory/subharmonic-functions/poisson-extension-specification.md): gives the harmonic extension of boundary data on a disc.
- [Spectral theorem for normal matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md): a Hermitian matrix is normal, so a unitary change of coordinates can isolate a negative eigenvalue on a diagonal.
- [The Laplacian along an affine complex line is four times the complex Hessian quadratic form](laplacian-along-an-affine-complex-line.md)

## Expansion


The affine-line restriction formula identifies the Laplacian along each complex line with four times the complex Hessian quadratic form in that line’s direction. Attach the one-variable implication that a $C^2$ subharmonic function has nonnegative Laplacian (Lebl, §2.4, Proposition 2.4.6 and Exercise 2.4.14, p. 82) to obtain the required sign.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.4, Proposition 2.4.9, p. 85, and the local one-variable criterion, Proposition 2.4.6, p. 82; the proof of its subharmonic-to-nonnegative-Laplacian direction is posed as an exercise in Exercise 2.4.14.

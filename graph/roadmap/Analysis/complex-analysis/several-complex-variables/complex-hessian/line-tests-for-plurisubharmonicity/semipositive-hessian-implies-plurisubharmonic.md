# A semipositive complex Hessian makes a C² function plurisubharmonic

Let $U\subseteq\mathbb C^n$ be open and $u:U\to\mathbb R$ be twice continuously differentiable in the real coordinates. If the Hermitian matrix with entries $\partial^2u/(\partial\bar z_j\,\partial z_k)$ is positive semidefinite at every point of $U$, then $u$ is plurisubharmonic on $U$.

## Depends on

- [Plurisubharmonicity on an open set by restriction to complex lines](plurisubharmonic-on-an-open-set.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Complex Hessian](../complex-hessian.md): Lebl orders the rows by the barred index and the columns by the unbarred index.
- [Is Semipositive Hessian](../../../../../AlgebraicGeometry/arakelov-geometry/adelic-metrics-and-heights/hermitian-line-bundles-on-arithmetic-models/hermitian-local-chern-models/is-semipositive-hessian.md): nonnegative Hermitian quadratic form at every point.

## Proof depends on

- [Weak maximum principle for subharmonic functions](../../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-laplaci.md): bounds a slice minus its harmonic comparison by its boundary maximum.
- [Complex Hessian](../complex-hessian.md): Specializing the linked real-Hessian formula to $j=k$ and using symmetry of the real Hessian gives one quarter of the slice Laplacian. Only its sign is needed here.

## Expansion

Attach the affine complex-line change of coordinates and chain rule relating its planar Laplacian to the restricted complex Hessian.

## Related topics

- [Plurisubharmonic polynomials on ℂ²](../../plurisubharmonic-polynomials/is-plurisubharmonic.md): this base notion concerns real-valued polynomials on two-dimensional complex space.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.4, Proposition 2.4.9, p. 85, using the nonnegative-Laplacian-to-subharmonic direction proved in Proposition 2.4.6, p. 82. The one-variable Wirtinger factor is posed as an exercise in Exercise 2.4.2, p. 79; the exact normalization here uses the linked Hessian formula.

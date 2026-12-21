# Harmonic products in parabolic coordinates

On a regular parabolic coordinate patch, let $n$ be a positive integer. Take $S(\sigma)$ to be either $\cosh(n\sigma)$ or $\sinh(n\sigma)$, and $T(\tau)$ to be either $\cos(n\tau)$ or $\sin(n\tau)$. Each product $S(\sigma)T(\tau)$ gives a harmonic function on the patch, as does every linear combination of the four products. These are individual harmonic modes; no periodic boundary condition on a parabolic coordinate is imposed.

## Depends on

- [Confocal parabolic coordinates in the plane](confocal-parabolic-coordinates-in-the-plane.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Is Harmonic On](../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): take the real planar function whose pullback on the patch is the displayed product; harmonicity means it is twice continuously differentiable there with zero Laplacian.

## Proof depends on

- [Laplace operator in parabolic coordinates](laplace-operator-in-parabolic-coordinates.md): the second derivatives in the two coordinates contribute $n^2ST$ and $-n^2ST$.
- [Linear combinations of harmonic functions are harmonic](../../../../potential-theory/harmonic-functions-in-the-plane/laplacian-linear-combination-eq-zero.md): apply linearity to the four individual harmonic modes on the same patch.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=287), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.A.2, (8.A.5) and the following application of the four products in (8.A.3), p. 277. Only the positive-integer products are taken here. For the individual derivative inputs, see pinned Mathlib’s [real sine and cosine derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L331-L373) and [real hyperbolic sine and cosine derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L311-L353).

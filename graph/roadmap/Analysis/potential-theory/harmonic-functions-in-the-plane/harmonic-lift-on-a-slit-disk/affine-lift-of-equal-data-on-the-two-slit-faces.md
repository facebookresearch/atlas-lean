# Affine lift of equal data on the two slit faces

Use $0<r<1$, $-\pi<\theta<\pi$ and $(x,y)=(r\cos\theta,r\sin\theta)$. A harmonic function $u$ is sought with value $1-r$ on each open face of the cut and zero on the open outer circle. Writing $u=1+x+w$ changes this into a harmonic problem for $w$ with zero values on both cut faces and outer-circle data $-1-\cos\theta$. The two faces have separate traces even though both lie on the same Cartesian radius.

## Depends on

- [The Euclidean plane](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Second derivative along a line](../../maximum-principle-for-harmonic-functions/iterated-fderiv-two-apply-eq-deriv-deriv.md): the restriction of $1+x$ to either Cartesian coordinate line is affine, so both diagonal second derivatives vanish.
- [Linear combinations of harmonic functions are harmonic](../laplacian-linear-combination-eq-zero.md): the affine lift has zero Hessian; at either cut face $x=-r$, and on the unit circle $x=\cos\theta$. Subtract its two prescribed traces.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=244), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.2, Example 6.5.2, problem and affine reduction, p. 234; polar coordinates in §6.3.1, p. 219.

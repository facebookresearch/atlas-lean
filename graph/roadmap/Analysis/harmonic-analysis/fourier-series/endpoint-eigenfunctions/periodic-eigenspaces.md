# Periodic eigenspaces on the interval from −π to π

Consider $y''+\lambda y=0$ on $[-\pi,\pi]$, with $y(-\pi)=y(\pi)$ and $y'(-\pi)=y'(\pi)$. Its real eigenvalues are exactly $n^2$ for integers $n\ge0$. At zero the eigenspace is the space of constants. At each positive eigenvalue $n^2$ it is two-dimensional, with basis $t\mapsto\cos(nt)$ and $t\mapsto\sin(nt)$: every eigenfunction there is

$$y(t)=A\cos(nt)+B\sin(nt),\qquad (A,B)\in\mathbb R^2\setminus\{(0,0)\}.$$

There are no negative eigenvalues.

## Depends on

- [Eigenfunctions with Neumann or periodic endpoint conditions](endpoint-eigenfunctions.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): the two displayed functions are independent over the reals.

## Proof depends on

- [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md) and [For μ > 0, the modal response is an oscillation at √μ](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md): comparing the sine–cosine solution and its derivative at $\pm\pi$ requires both $A\sin(\sqrt{\lambda}\pi)=0$ and $B\sin(\sqrt{\lambda}\pi)=0$.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): uniqueness on the interval identifies the general trigonometric solution from its initial values, without a global-domain assumption.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the zero-parameter solution is affine and equality of its endpoint values forces its slope to vanish.

## Expansion

Attach the hyperbolic exclusion for negative parameters and the sine-zero criterion in the positive-parameter endpoint calculation of Lebl’s Example 4.1.5, p. 192.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.1.2, equation (4.3), p. 190, and Example 4.1.5, p. 192.

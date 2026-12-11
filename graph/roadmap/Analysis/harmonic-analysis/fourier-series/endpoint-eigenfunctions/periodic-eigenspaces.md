# Periodic eigenspaces on the interval from −π to π

Consider $y''+\lambda y=0$ on $[-\pi,\pi]$, with $y(-\pi)=y(\pi)$ and $y'(-\pi)=y'(\pi)$. Its real eigenvalues are exactly $n^2$ for integers $n\ge0$. At zero the eigenspace is the space of constants. At each positive eigenvalue $n^2$ it is two-dimensional, with basis $t\mapsto\cos(nt)$ and $t\mapsto\sin(nt)$: every eigenfunction there is

$$y(t)=A\cos(nt)+B\sin(nt),\qquad (A,B)\in\mathbb R^2\setminus\{(0,0)\}.$$

There are no negative eigenvalues.

## Depends on

- [Eigenfunctions with Neumann or periodic endpoint conditions](endpoint-eigenfunctions.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md): the two real functions are independent and span the eigenspace.

## Proof depends on

- [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md) and [For μ > 0, the modal response is an oscillation at √μ](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md): comparing the sine–cosine solution and its derivative at $\pm\pi$ requires both $A\sin(\sqrt{\lambda}\pi)=0$ and $B\sin(\sqrt{\lambda}\pi)=0$.
- [Evenness of real cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L600 "Real.cos_neg") and [oddness of real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L591 "Real.sin_neg"): these give the value and slope comparisons at the opposite endpoints.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): uniqueness on the interval identifies the general trigonometric solution from its initial values, without a global-domain assumption.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the zero-parameter solution is affine and equality of its endpoint values forces its slope to vanish.
- [Zeros of real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L526 "Real.sin_eq_zero_iff"): for positive $k=\sqrt{\lambda}$, $\sin(k\pi)=0$ precisely when $k$ is a positive integer.
- [Nonvanishing of real hyperbolic sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L410 "Real.sinh_ne_zero"): for $k=\sqrt{-\lambda}>0$, $\sinh(k\pi)$ does not vanish.

## Expansion

Attach the corresponding negative-parameter hyperbolic solution pair and its use with matching endpoint values and slopes in Lebl’s Example 4.1.5, p. 192, referring back to pp. 191–192.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.1.2, equation (4.3), p. 190, and Example 4.1.5, p. 192.

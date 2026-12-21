# Periodic eigenspaces on the interval from −π to π

Consider $y''+\lambda y=0$ on $[-\pi,\pi]$, with $y(-\pi)=y(\pi)$ and $y'(-\pi)=y'(\pi)$. Its real eigenvalues are exactly $n^2$ for integers $n\ge0$. At zero the eigenspace is the space of constants. At each positive eigenvalue $n^2$ it is two-dimensional, with basis $t\mapsto\cos(nt)$ and $t\mapsto\sin(nt)$: every eigenfunction there is

$$y(t)=A\cos(nt)+B\sin(nt),\qquad (A,B)\in\mathbb R^2\setminus\{(0,0)\}.$$

There are no negative eigenvalues.

## Depends on

- [Eigenfunctions with Neumann or periodic endpoint conditions](endpoint-eigenfunctions.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md): the two real functions are independent and span the eigenspace.

## Proof depends on

- [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md) and [For μ > 0, the modal response is an oscillation at √μ](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md): The value condition gives $B\sin(\sqrt\lambda\pi)=0$. The derivative condition gives $A\sin(\sqrt\lambda\pi)=0$; its verification is posed as an exercise in Example 4.1.5.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): uniqueness on the interval identifies the general trigonometric solution from its initial values, without a global-domain assumption.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): the zero-parameter solution is affine and equality of its endpoint values forces its slope to vanish.

## Expansion

- Prove that $\cos(-x)=\cos x$ for every real $x$ (Mathlib, `Real.cos_neg`).
- Prove that $\sin(-x)=-\sin x$ for every real $x$ (Mathlib, `Real.sin_neg`).
- Prove that $\sin x=0$ if and only if $x=n\pi$ for some integer $n$, for every real $x$ (Mathlib, `Real.sin_eq_zero_iff`).
- Prove that $\cosh(-x)=\cosh x$ for every real $x$ (Mathlib, `Real.cosh_neg`).
- Prove that $\sinh(-x)=-\sinh x$ for every real $x$ (Mathlib, `Real.sinh_neg`).
- Prove that $\sinh x\ne0$ if and only if $x\ne0$, for every real $x$ (Mathlib, `Real.sinh_ne_zero`).
- Prove that for $\lambda<0$ every solution of $y''+\lambda y=0$ on $[-\pi,\pi]$ has the form $y(t)=A\cosh(\sqrt{-\lambda}\,t)+B\sinh(\sqrt{-\lambda}\,t)$ with real constants $A$ and $B$ (stated without proof in Lebl, 2026, Example 4.1.4, p. 191).

## Sources

- Mathlib, [cosine parity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L600 "Real.cos_neg"), [sine parity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L591 "Real.sin_neg"), [sine-zero criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L526 "Real.sin_eq_zero_iff") and [hyperbolic sine nonvanishing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L410 "Real.sinh_ne_zero").

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §4.1.2, (4.3), p. 190, and Example 4.1.5, p. 192, for the periodic spectrum and eigenspaces. For positive parameter the derivative-matching check is posed as an exercise in the example; the negative case is stated without repeating the calculation.
- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, sixth edition, version 6.12 (2026), read; the step locators follow this version.

- Mathlib, [hyperbolic cosine parity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L771 "Real.cosh_neg") and [hyperbolic sine parity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L756 "Real.sinh_neg").

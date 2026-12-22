# Neumann eigenspaces on the interval from zero to π

For $y''+\lambda y=0$ on $[0,\pi]$ with $y'(0)=y'(\pi)=0$, the real eigenvalues are precisely $n^2$ for integers $n\ge0$. At $\lambda=0$ the eigenspace consists of the constant functions. For every integer $n\ge1$, the whole eigenspace at $\lambda=n^2$ consists of

$$y(t)=A\cos(nt),\qquad A\in\mathbb R.$$

In particular, every eigenspace listed here is one-dimensional; there is no negative eigenvalue.

## Depends on

- [Eigenfunctions with Neumann or periodic endpoint conditions](endpoint-eigenfunctions.md)
- [Sealed-end cosine mode of a cable](../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/cos-mode.md): the spatial cosine mode with interval length $\pi$.

## Proof depends on

- [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md) and [For μ > 0, the modal response is an oscillation at √μ](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md): the two initial values determine the cosine and sine coefficients. The left zero slope removes the sine term.
- [Variation of constants on a compact interval](../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): interval uniqueness applied to $(y,y')$ justifies using the solution with those initial values on the whole interval.
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): at $\lambda=0$ the slope is constant and its endpoint value is zero.
- [For L ≠ 0, every sealed-end mode has zero slope at x = L](../../../../Biology/mathematical-neuroscience/time-dependent-passive-cable-equation/deriv-cos-mode-length.md): the cosine modes satisfy the right endpoint condition.

## Expansion

- Prove that $\sin x=0$ if and only if $x=n\pi$ for some integer $n$, for every real $x$ (Mathlib, `Real.sin_eq_zero_iff`).
- Prove that $\sinh x\ne0$ if and only if $x\ne0$, for every real $x$ (Mathlib, `Real.sinh_ne_zero`).
- Prove that for $\lambda<0$ every solution of $y''+\lambda y=0$ on $[0,\pi]$ has the form $y(t)=A\cosh(\sqrt{-\lambda}\,t)+B\sinh(\sqrt{-\lambda}\,t)$ with real constants $A$ and $B$ (stated without proof in Lebl, 2026, Example 4.1.4, p. 191).

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): prescribing zero values instead of zero slopes gives positive squares only.

## Sources

- Mathlib, [sine-zero criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L526 "Real.sin_eq_zero_iff") and [hyperbolic sine nonvanishing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L410 "Real.sinh_ne_zero").

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.1.2, equation (4.2), p. 190, and Example 4.1.4, pp. 191–192, including the separate zero and negative cases.
- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, sixth edition, version 6.12 (2026), read; the step locators follow this version.

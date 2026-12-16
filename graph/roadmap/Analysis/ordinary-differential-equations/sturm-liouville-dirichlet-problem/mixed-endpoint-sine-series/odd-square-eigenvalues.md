# Odd-square eigenvalues for mixed endpoint conditions

For the equation $-y''=\lambda y$ on $[0,\pi/2]$ with $y(0)=0$ and $y'(\pi/2)=0$, the eigenvalues are exactly

$$\lambda_n=(2n-1)^2,\qquad n=1,2,\ldots.$$

The eigenfunctions at $\lambda_n$ are the nonzero real multiples of $x\mapsto\sin((2n-1)x)$. In particular there is no constant mode.

## Depends on

- [Mixed value and slope eigenproblem on the half-pi interval](mixed-endpoint-eigenproblem.md)

## Proof depends on

- [Zero derivative within a closed interval gives a constant function](../../linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): for $\lambda=0$ the slope is constant; the right condition sets this slope to zero and the left condition then sets the value to zero.
- [For μ ≥ 0, the modal response solves q″ + μ q = 0 with its data](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-solves.md) and [For μ > 0, the modal response is an oscillation at √μ](../../../../Physics/classical-mechanics/particles-and-oscillations/modal-analysis-of-multi-degree-of-freedom-system/modal-coordinate-of-pos.md): at positive $\lambda$, imposing the left endpoint condition leaves the sine term only.
- [Variation of constants on a compact interval](../../variation-of-constants-on-a-compact-interval.md): uniqueness for the system of $y$ and $y'$ identifies the solution with the trigonometric one having the same data at zero.
- [Pointwise derivative of a Dirichlet sine eigenfunction](../../green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-has-deriv-at.md): after rescaling the argument, the endpoint derivative of $\sin(\sqrt{\lambda}\,x)$ is $\sqrt{\lambda}\cos(\sqrt{\lambda}\,\pi/2)$.

## Expansion

- Prove that every eigenvalue $\lambda$ of $(py')'-qy+\lambda ry=0$ on $[a,b]$ with $\alpha_1y(a)-\alpha_2y'(a)=0$ and $\beta_1y(b)+\beta_2y'(b)=0$ is nonnegative when $p,p',q,r$ are continuous, $p,r>0$ on $[a,b]$, $q\ge0$ and $\alpha_1,\alpha_2,\beta_1,\beta_2\ge0$ (stated without proof in Lebl, 2026, §5.1.1, Theorem 5.1.1, p. 275).
- Prove that for real $t$, $\cos t=0$ exactly when $t$ is an odd integer multiple of $\pi/2$ (used without proof in Lebl, 2026, §5.1.4, Example 5.1.4, p. 279).

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../dirichlet-eigenvalues-eq-nat-sq.md): prescribing zero values at both ends of that interval gives all positive integer squares, not just the odd squares.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §5.1.4, Example 5.1.4, pp. 279–280, and §5.1.1, Theorem 5.1.1, p. 275, as invoked there to exclude negative eigenvalues.
- Mathlib, [real cosine-zero criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean#L302 "Real.cos_eq_zero_iff").

# Matching exponential modes at the two strip boundaries

Fix $b>0$ and a nonzero tangential frequency $\xi$, put $k=|\xi|$, and write $G,H$ for the transformed lower and upper values at that frequency. Consider the transformed height equation on $0<y<b$, with endpoint values understood as traces. A solution of $U''-k^2U=0$ in the height variable has the form $U(y)=A e^{-ky}+B e^{ky}$. Imposing $U(0)=G$ and $U(b)=H$ determines both amplitudes:

$$A=\frac{e^{kb}G-H}{2\sinh(kb)},\qquad B=\frac{H-e^{-kb}G}{2\sinh(kb)},\qquad \sinh t=\frac{e^t-e^{-t}}2.$$

Neither exponential is discarded: the vertical interval is finite and there are two boundary values.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)
- [Exp Solution](../../../ordinary-differential-equations/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Zero derivative within a closed interval gives a constant function](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): on each compact interval inside $(0,b)$ the height equation makes $e^{-ky}(U'+kU)$ and $e^{ky}(U'-kU)$ constant, componentwise. This gives the two exponential modes throughout the interior; take traces to impose the two boundary equations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.3.5, p. 202, (5.3.17) as used in the strip, (5.3.29)–(5.3.30) and the subsequent coefficient display; transformed equation (5.3.15), p. 200. For the derivation of the height equation, see Theorem 5.2.3(iii), pp. 185–186. Under its differentiability and integrability hypotheses, pinned Mathlib’s [Real.fourier_iteratedDeriv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransformDeriv.lean#L821 "Real.fourier_iteratedDeriv") gives the tangential multiplier after the angular-frequency change of variables.

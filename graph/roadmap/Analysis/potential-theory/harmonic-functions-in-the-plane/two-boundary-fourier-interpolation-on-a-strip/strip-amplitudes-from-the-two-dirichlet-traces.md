# Strip amplitudes from the two Dirichlet traces

Fix $b>0$ and a nonzero tangential frequency $\xi\in\mathbb R$, and write $k=|\xi|$. Let $G,H\in\mathbb C$ be the transformed Dirichlet data at heights $0$ and $b$, respectively. Write the strip mode as $U(y)=A e^{-ky}+B e^{ky}$ for $0\le y\le b$, with $A,B\in\mathbb C$.

The trace conditions $U(0)=G$ and $U(b)=H$ give the system

$$
A+B=G,\qquad A e^{-kb}+B e^{kb}=H.
$$

These equations determine the two amplitudes:

$$
A=\frac{e^{kb}G-H}{2\sinh(kb)},\qquad
B=\frac{H-e^{-kb}G}{2\sinh(kb)}.
$$

Here $\sinh t=(e^t-e^{-t})/2$ for real $t$.

## Depends on

- [Dirichlet traces on a horizontal strip](dirichlet-traces-on-a-horizontal-strip.md)
- [Exponential modes of the strip height equation](exponential-modes-of-the-strip-height-equation.md)
- [Complex hyperbolic sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md)

## Proof depends on

- [Value of the complex exponential at zero](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=212), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 18 December 2026), §5.3.5, p. 202, (5.3.26)–(5.3.28), the strip form of (5.3.17), (5.3.29)–(5.3.30) and the coefficient formulas just before (5.3.31).
- Mathlib, [Real.sinh_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L749 "Real.sinh_eq") and [Real.sinh_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/DerivHyp.lean#L410 "Real.sinh_ne_zero"), for the exponential formula and nonvanishing at nonzero real arguments.

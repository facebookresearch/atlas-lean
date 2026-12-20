# Neumann reflection of sine displacement on a half-line

On $\{(x,t):x,t\ge0\}\setminus\{(0,0)\}$ define

$$u(x,t)=\begin{cases}\sin x\,\cos t,&x\ge t,\\ \sin t\,\cos x,&x\le t.\end{cases}$$

Both expressions give $\sin t\cos t$ on $x=t$, so $u$ is continuous. It is $C^2$ and solves $u_{tt}=u_{xx}$ on each open region $x>t>0$ and $0<x<t$. For $x>0$ the initial values are $u(x,0)=\sin x$ and $u_t(x,0)=0$; for $t>0$ one has $u_x(0,t)=0$, with one-sided derivatives at these edges. Equivalently, $u(x,t)=(G(x+t)+G(x-t))/2$ for the even extension $G(s)=\sin|s|$. No classical derivative on the separating ray is asserted.

## Depends on

- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): gives the characteristic average on each smooth branch of the even reflection.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=91), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.4, Corollary 2.6.4(ii) and the reflected-data formula, pp. 80–81; Example 2.6.9(b), (2.6.53)–(2.6.54), p. 81. Ivrii derives the two open-region formulas by even continuation.
- Pinned Mathlib: [parity and addition for real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L591-L595) and [subtraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L609-L611), used to evaluate the two reflected averages.

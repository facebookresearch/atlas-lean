# Neumann reflection of sine displacement on a half-line

For the unit-speed wave equation $u_{tt}=u_{xx}$ on $x,t>0$, prescribe $u(x,0)=\sin x$, $u_t(x,0)=0$ for $x>0$ and $u_x(0,t)=0$ for $t>0$. Even reflection of the displacement and zero velocity give the wave profile

$$u(x,t)=\begin{cases}\sin x\,\cos t,&x>t>0,\\ \sin t\,\cos x,&0<x<t.\end{cases}$$

The two expressions agree on $x=t$ by continuity. They are classical solutions on the two open regions; the statement does not require a classical derivative across their common characteristic. The boundary condition is imposed for positive time, not at the initial corner.

## Depends on

- [Classical solution of the Cauchy problem for the wave equation on the line](classical-solution-of-the-wave-equation-on-the-line.md): the wave equation holds classically on each of the indicated open regions, not globally across the ray.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): Ivrii evaluates the zero-velocity average of the even extension $G(s)=\sin|s|$ at $x+t$ and $x-t$. For $0<x<t$ the second term is $\sin(t-x)$. The linked classical theorem does not apply directly at the kink of $G$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=91), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.6.4, Corollary 2.6.4(ii) and the reflected-data formula, pp. 80–81; Example 2.6.9(b), (2.6.53)–(2.6.54), p. 81. Ivrii derives the two open-region formulas by even continuation. The derivative-jump calculation and smooth approximation in the PR description are independent checks, not additional assertions attributed to Example 2.6.9(b).
- Pinned Mathlib: [parity and addition for real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L591-L595) and [subtraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L609-L611), used to evaluate the two reflected averages.

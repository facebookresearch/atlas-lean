# Mass-scaled profile for linear Airy evolution

Let $\phi:\mathbb R\to\mathbb R$ be three times differentiable. Suppose $u(x,t)=t^{-1/3}\phi(\xi)$, with $\xi=xt^{-1/3}$, solves $u_t=u_{xxx}$ on the line for $t>0$. This choice gives the spatial dilation and the amplitude the same weight. Then the profile satisfies

$$\phi'''=-\tfrac13(\xi\phi)'.$$

There is a constant $C$ with $\phi^{\prime\prime}+\xi\phi/3=C$ on $\mathbb R$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=127), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.B, Example 3.B.2, (3.B.6) and the two profile equations immediately following it, p. 117, with the dilation convention introduced in Example 3.B.1 on p. 116.
- For the elementary derivative rules used in this reduction, see the pinned Mathlib [scalar product rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Mul.lean#L254-L256) and [constant real powers at positive arguments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean#L702-L704).

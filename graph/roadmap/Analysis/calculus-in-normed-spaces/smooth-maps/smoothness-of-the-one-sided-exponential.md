# Smoothness of the one-sided exponential

Let $\phi:\mathbb R\to\mathbb R$ be given by

$$
\phi(t)=\begin{cases}\exp(-1/t),&t>0,\\0,&t\le0.\end{cases}
$$

For every order $n\in\mathbb N\cup\{\infty\}$, the function $\phi$ is of class $C^n$ on $\mathbb R$.

## Sources

- Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5, [§3.1, Example 3.1.8, p. 109](https://www.jirka.org/scv/scv.pdf#page=109). Exercise 3.1.7 there asks for the proof.
- Mathlib, [`expNegInvGlue`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L35-L41) for the function and [`expNegInvGlue.contDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean#L138-L141) for all the stated differentiability orders.

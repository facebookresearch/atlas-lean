# The total derivative agrees with the sign function

For every real $x$, Mathlib’s total derivative of $t↦|t|$ at $x$ is the real value of the sign of $x$: $-1$ for $x<0$, $1$ for $x>0$ and $0$ for $x=0$. The zero case uses the default for a nonexistent derivative and does not assert differentiability there.

Source: Mathlib, [`deriv_abs`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Abs.lean#L205 "deriv_abs").

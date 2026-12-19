# The logarithmic sine integral over a half-turn

The real interval integral of $x↦\log(\sin x)$ from $0$ to $π$ equals $-π\log 2$. At both endpoints the sine is zero and Mathlib sets $\log 0=0$; changing those two values does not affect the integral.

Source: Mathlib, [`integral_log_sin_zero_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrals/Log.lean#L85 "integral_log_sin_zero_pi").

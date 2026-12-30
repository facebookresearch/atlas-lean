# Evaluation of the Gaussian integral on the real line

For every real $b$, Mathlib’s totalised Bochner integral of $x↦e^{-b x^2}$ over the real line with Lebesgue measure equals $\sqrt{π/b}$. For $b>0$ the integrand is integrable. For $b≤0$ it is not integrable, so the totalised Bochner integral is zero. In particular, at $b=0$ the integrand is the constant $1$, whose ordinary extended Lebesgue integral is infinite, not zero. The formula gives zero at $b=0$ by total real division, and at $b<0$ because the real square root of a negative number is zero.

Source: Mathlib, [`integral_gaussian`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L210 "integral_gaussian").

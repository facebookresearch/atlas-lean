# Evaluation of the Gaussian integral on the real line

For each real $b$, the Lebesgue integral of $x↦e^{-b x^2}$ over the whole real line equals $\sqrt{π/b}$. For $b>0$ this is an ordinary convergent integral. For $b≤0$ the integrand is not integrable and Mathlib’s Bochner integral is zero; the right side is also zero because real division by zero is zero and the real square root of a negative number is zero.

Source: Mathlib, [`integral_gaussian`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L210 "integral_gaussian").

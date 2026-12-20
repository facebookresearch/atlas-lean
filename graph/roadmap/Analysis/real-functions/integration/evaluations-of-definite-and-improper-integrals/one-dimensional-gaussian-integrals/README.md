# One-dimensional Gaussian integrals

For each real $b$, the Lebesgue integral of $x↦e^{-b x^2}$ over the whole real line equals $\sqrt{π/b}$. For $b>0$ this is an ordinary convergent integral. For $b≤0$ the integrand is not integrable and Mathlib’s Bochner integral is zero; the right side is also zero because real division by zero is zero and the real square root of a negative number is zero.

## Idea

For positive $b$, increasing $b$ narrows the bell curve without changing its height at the origin. Rescaling the horizontal coordinate by $\sqrt b$ explains the inverse square-root dependence of its area.

## Statements

- [Evaluation of the Gaussian integral on the real line](evaluation-of-the-gaussian-integral-on-the-real.md) (`integral_gaussian`)

## In Mathlib

- [`integral_gaussian_complex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L236 "integral_gaussian_complex") — For a complex parameter with positive real part, the whole-line integral is the principal square root of $π/b$, where $b$ is that parameter.
- [`integral_gaussian_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L289 "integral_gaussian_Ioi") — On the positive real half-line the integral is half the whole-line value for any real parameter, with the same zero convention.
- [`integral_gaussian_complex_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L275 "integral_gaussian_complex_Ioi") — For a complex parameter with positive real part, the positive-half-line integral is half the principal-square-root value.

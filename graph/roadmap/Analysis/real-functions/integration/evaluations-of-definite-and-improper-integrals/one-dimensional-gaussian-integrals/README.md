# One-dimensional Gaussian integrals

For every real $b$, Mathlib’s totalised Bochner integral of $x↦e^{-b x^2}$ over the real line with Lebesgue measure equals $\sqrt{π/b}$. For $b>0$ the integrand is integrable. For $b≤0$ it is not integrable, so the totalised Bochner integral is zero. In particular, at $b=0$ the integrand is the constant $1$, whose ordinary extended Lebesgue integral is infinite, not zero. The formula gives zero at $b=0$ by total real division, and at $b<0$ because the real square root of a negative number is zero.

## Idea

For positive $b$, increasing $b$ narrows the bell curve without changing its height at the origin. Rescaling the horizontal coordinate by $\sqrt b$ explains the inverse square-root dependence of its area.

## Statements

- [Evaluation of the Gaussian integral on the real line](evaluation-of-the-gaussian-integral-on-the-real.md) (`integral_gaussian`)

## In Mathlib

- [`integral_gaussian_complex`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L236 "integral_gaussian_complex") — For a complex parameter with positive real part, the whole-line integral is the principal square root of $π/b$, where $b$ is that parameter.
- [`integral_gaussian_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L289 "integral_gaussian_Ioi") — On the positive real half-line the integral is half the whole-line value for any real parameter, with the same zero convention.
- [`integral_gaussian_complex_Ioi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L275 "integral_gaussian_complex_Ioi") — For a complex parameter with positive real part, the positive-half-line integral is half the principal-square-root value.

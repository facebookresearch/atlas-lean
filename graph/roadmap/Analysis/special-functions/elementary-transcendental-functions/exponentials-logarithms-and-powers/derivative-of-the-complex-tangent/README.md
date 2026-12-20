# Derivative of the complex tangent

If $z\in\mathbb C$ satisfies $\cos z\ne0$, then the complex tangent has derivative $1/(\cos z)^2$ at $z$. Here the derivative is with respect to the complex variable and $\tan z=\sin z/\cos z$. The hypothesis excludes all zero denominators; this theorem does not claim differentiability at a pole.

## Idea

Writing tangent as a quotient introduces a squared denominator. In the numerator, the derivatives of sine and cosine leave the sum of their squares, which is one.

## Statements

- [A reciprocal squared cosine off the poles](a-reciprocal-squared-cosine-off-the-poles.md) (`Complex.hasDerivAt_tan`)

## In Mathlib

- [The derivative of the denominator in the sine-over-cosine quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L95 "Complex.hasDerivAt_cos") (`Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv`, `Complex.hasDerivAt_cos`)

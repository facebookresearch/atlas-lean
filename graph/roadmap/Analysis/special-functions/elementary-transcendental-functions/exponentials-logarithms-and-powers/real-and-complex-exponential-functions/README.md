# Real and complex exponential functions

- [Complex exponential](complex-exponential.md)
- [Complex solutions of sin z = β cos z for real β](sine-equal-to-a-real-multiple-of-cosine.md)
- [Complex exponential in real coordinates](complex-exponential-in-real-coordinates.md)
- [Value of the complex exponential at zero](value-of-the-complex-exponential-at-zero.md)
- [Addition law for the complex exponential](addition-law-for-the-complex-exponential.md)
- [Natural powers of the complex exponential](natural-powers-of-the-complex-exponential.md)
- [Reciprocal of the complex exponential](reciprocal-of-the-complex-exponential.md)
- [Modulus of the complex exponential](modulus-of-the-complex-exponential.md)
- [Equality of unit-circle exponentials](equality-of-unit-circle-exponentials.md)
- [Fibres of the complex exponential](fibres-of-the-complex-exponential.md)
- [The complex exponential is holomorphic and equal to its own derivative](complex-exponential-derivative.md)
- [Branches of complex powers and exponentials](branches-of-complex-powers-and-exponentials/README.md)
- [Linear lower bound for the exponential](add-one-le-exp.md)
- [Growth of the real exponential at positive infinity](tendsto-exp-at-top.md)
- [Regularity of the real exponential](cont-diff-exp.md)
- [Convexity of the real exponential](convex-on-exp.md)
- [Real sine and cosine](real-sine-and-cosine/README.md)
- [Complex sine](complex-sine.md)
- [Complex cosine](complex-cosine.md)
- [Zeros of the complex sine](zeros-of-the-complex-sine.md)
- [Zeros of the complex cosine](zeros-of-the-complex-cosine.md)
- [Complex tangent](complex-tangent.md)
- [Complex cotangent](complex-cotangent.md)
- [Periodicity of the complex tangent](periodicity-of-the-complex-tangent.md)
- [Periodicity of the complex cotangent](periodicity-of-the-complex-cotangent.md)
- [Complex hyperbolic sine](complex-hyperbolic-sine.md)
- [Zeros of the complex hyperbolic sine](zeros-of-the-complex-hyperbolic-sine.md)
- [Real hyperbolic sine](real-hyperbolic-sine.md)
- [Complex hyperbolic cosine](complex-hyperbolic-cosine.md)
- [Complex hyperbolic tangent](complex-hyperbolic-tangent.md)
- [Complex hyperbolic tangent as a quotient](hyperbolic-tangent-as-a-quotient.md)
- [Complex hyperbolic cotangent as a quotient](complex-hyperbolic-cotangent-as-a-quotient.md)
- [Exponential formula for the complex hyperbolic cotangent](complex-hyperbolic-cotangent-in-exponential-form.md)
- [Identities for complex sine and cosine](identities-for-complex-sine-and-cosine/README.md)

## In Mathlib

The complex exponential [never vanishes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Exponential.lean#L161 "Complex.exp_ne_zero") and has [period $2\pi i$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1221 "Complex.exp_periodic").

For complex arguments, sine is [odd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L280 "Complex.sin_neg") and cosine is [even](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L320 "Complex.cos_neg"). Both have period $2\pi$ ([sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1069 "Complex.sin_add_two_pi"), [cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1116 "Complex.cos_add_two_pi")). A shift by $\pi/2$ takes [sine to cosine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1167 "Complex.sin_add_pi_div_two") and [cosine to minus sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean#L1173 "Complex.cos_add_pi_div_two").

The addition formulas for [sine](identities-for-complex-sine-and-cosine/sine-of-a-complex-sum.md) and [cosine](identities-for-complex-sine-and-cosine/cosine-of-a-complex-sum.md) hold on $\mathbb C$, as do the [sum of squares identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L471 "Complex.cos_sq_add_sin_sq") and the [cosine double-angle formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L473 "Complex.cos_two_mul'"). The complex derivatives are [$(\sin)'(z)=\cos z$](identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md) and [$(\cos)'(z)=-\sin z$](identities-for-complex-sine-and-cosine/complex-derivative-of-cosine.md).

## Related topics

- [Power series of the exponential function](../real-exponential-power-series.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), §3.4, Propositions 3.4.2 and 3.4.5, pp. 48–50; §8.1, Example 8.1.3, p. 121.
- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf), version 1.10, §1.2.1, pp. 14–15 (exponential, sine and cosine), and §1.2.4, equation (1.2), p. 17 (exponential periodicity).

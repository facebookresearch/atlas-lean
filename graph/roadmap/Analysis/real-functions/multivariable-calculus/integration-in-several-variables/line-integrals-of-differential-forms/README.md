# Line integrals of differential forms

Let $E,F$ be normed spaces over the same real- or complex-like scalar field $K$ (with its real scalars, conjugation, real and imaginary parts, as for $\mathbb R$ or $\mathbb C$). Write $L(E,F)$ for the continuous $K$-linear maps $E\to F$. For a one-form $ω:E→L(E,F)$ with continuous linear values and a continuous path $γ:[0,1]→E$, the curve integral is the Bochner integral from zero to one of $ω(γ(t))(γ′(t))$. The velocity uses the real derivative within $[0,1]$ of the path extended constantly beyond its endpoints, using zero when the derivative is not defined. Mathlib uses zero for its integral when the target is not complete or the integrand is not integrable.

## Idea

The form turns a velocity vector into a value in the target space before integration. The path therefore supplies both a position and a direction at each parameter.

## Statements

- [Integrating a one-form along a path](integrating-a-one-form-along-a-path.md) (`curveIntegral`)

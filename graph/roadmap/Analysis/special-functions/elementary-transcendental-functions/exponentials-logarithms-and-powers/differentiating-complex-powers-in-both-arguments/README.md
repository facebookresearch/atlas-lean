# Differentiating complex powers in both arguments

For $z$ outside the nonpositive real axis and $w\in\mathbb C$, the map $(z,w)\mapsto z^w$ has complex strict Fréchet derivative $(h,k)\mapsto wz^{w-1}h+z^w\log(z)k$ at $(z,w)$, where $(h,k)\in\mathbb C^2$ is the increment. Both powers and logarithms use the principal branch, with argument in $(-\pi,\pi]$.

## Idea

The two increments have different effects. Varying the base differentiates a power, whereas varying the exponent differentiates an exponential whose rate is $\log z$.

## Statements

- [The joint strict derivative of a power](the-joint-strict-derivative-of-a-power.md) (`Complex.hasStrictFDerivAt_cpow`)

## In Mathlib

- [Joint continuity when the base stays on the slit plane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Continuity.lean#L74 "continuousAt_cpow") (`Mathlib/Analysis/SpecialFunctions/Pow/Continuity`, `continuousAt_cpow`)

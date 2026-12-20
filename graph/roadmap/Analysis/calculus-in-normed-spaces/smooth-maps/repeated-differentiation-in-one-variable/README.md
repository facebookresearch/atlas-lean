# Repeated differentiation in one variable

Let $K$ be a nontrivially normed field, $E$ a normed $K$-space, and $f:K→E$. For a natural number $n$, the $n$th iterated derivative at $x∈K$ is the $n$th Fréchet derivative of $f$ at $x$, evaluated on $n$ copies of the scalar $1$. At order zero this gives $f(x)$. Each differentiation step uses the total derivative: at a point where the previous stage is not differentiable, that step returns zero. For $n≥2$ the final value can nevertheless be nonzero at a point where $f$ itself is not differentiable.

## Idea

A higher Fréchet derivative takes a direction in each argument. On a one-dimensional domain the unit direction fixes a coordinate: by multilinearity, inserting arbitrary scalars scales the value at the all-ones tuple by their product.

## Statements

- [The iterated derivative in one variable](the-iterated-derivative-in-one-variable.md) (`iteratedDeriv`)

## In Mathlib

- [`iteratedDeriv_sum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean#L507 "iteratedDeriv_sum") — How iterated differentiation distributes over a finite sum of sufficiently smooth functions.
- [`iteratedDerivWithin_zpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/IteratedDeriv/WithinZpow.lean#L31 "iteratedDerivWithin_zpow") — The formula for iterated derivatives of integer powers within an open set.

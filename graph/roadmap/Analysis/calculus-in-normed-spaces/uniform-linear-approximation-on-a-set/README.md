# Uniform linear approximation on a set

Let $E,F$ be normed spaces over a nontrivially normed field, $f:E→F$, $A:E→F$ continuous linear, $S⊆E$, and $c≥0$. The map $f$ approximates $A$ on $S$ with error constant $c$ when $‖f(x)-f(y)-A(x-y)‖≤c‖x-y‖$ for all $x,y∈S$. The condition is vacuous for the empty set.

## Idea

Translation does not affect the comparison. In particular, $x↦A(x)+b$ has zero error for every fixed $b∈F$, even though its values need not coincide with those of $A$.

## Statements

- [A Lipschitz bound on the error after subtracting a linear map](a-lipschitz-bound-on-the-error-after-subtracting.md) (`ApproximatesLinearOn`)

## In Mathlib

- [`ApproximatesLinearOn.exists_homeomorph_extension`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/InverseFunctionTheorem/FiniteDimensional.lean#L34 "ApproximatesLinearOn.exists_homeomorph_extension") — For real normed spaces with finite-dimensional target, a map approximating a continuous linear equivalence on a set has a global homeomorphic extension when its error constant is sufficiently small relative to the inverse norm and the target’s Lipschitz extension constant, or when the domain is a subsingleton.

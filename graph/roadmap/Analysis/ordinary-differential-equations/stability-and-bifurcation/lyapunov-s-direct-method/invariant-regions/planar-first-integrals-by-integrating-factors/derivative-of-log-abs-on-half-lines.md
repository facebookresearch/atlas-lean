# Derivative of the logarithm of absolute value on each half-line

For real $y$, on each of the two open half-lines $y>0$ and $y<0$, the function $y\mapsto\log|y|$, with $\log$ the [real logarithm](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md) and $|y|$ the absolute value, has [derivative](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) $1/y$ with respect to $y$.

## Sources

- [Mathlib, `Real.hasDerivAt_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L53), where the real logarithm of $y$ is $\log|y|$.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026; PDF SHA-256 1641e6219105402578b688d92a93cf202354c49f11135bc9a5180382fa2add7e), §1.8.2, Example 1.8.7, p. 70, where $\ln|y|$ is given as an antiderivative of $1/y$ without proof.

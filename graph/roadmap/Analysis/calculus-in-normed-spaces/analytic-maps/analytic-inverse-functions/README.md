# Analytic inverse functions

Let $K$ be a complete nontrivially normed field of characteristic zero. If $f:K→K$ is analytic at $x$ and $f′(x)≠0$, then the local inverse supplied by the inverse function theorem is analytic at $f(x)$.

## Idea

The nonzero linear term can be inverted. It determines the linear coefficient of the inverse and permits the remaining coefficients to be solved for in increasing degree.

## Statements

- [Analyticity of a scalar local inverse](analyticity-of-a-scalar-local-inverse.md) (`AnalyticAt.analyticAt_localInverse`)

## In Mathlib

- [The inverse series of a partial homeomorphism with invertible linear coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Inverse.lean#L656 "OpenPartialHomeomorph.hasFPowerSeriesAt_symm") (`Analytic/Inverse`)

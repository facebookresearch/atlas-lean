# The principal complex logarithm

For $z\in\mathbb C$ the principal logarithm is $\log|z|+i\arg(z)$, with principal argument in $(-\pi,\pi]$ and value zero at $z=0$.

## Idea

Multiplying a nonzero input by a positive real scales its magnitude without rotating it. Only the real part of its logarithm changes.

## Statements

- [Combining logarithmic magnitude and phase](combining-logarithmic-magnitude-and-phase.md) (`Complex.log`)

## In Mathlib

- [Local analyticity of the logarithm off the branch cut](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Analytic.lean#L28 "analyticAt_clog") (`Mathlib/Analysis/SpecialFunctions/Complex/Analytic`, `analyticAt_clog`)
- [Bounding the Taylor remainder for the logarithm near one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/LogBounds.lean#L141 "Complex.norm_log_sub_logTaylor_le") (`Mathlib/Analysis/SpecialFunctions/Complex/LogBounds`, `Complex.norm_log_sub_logTaylor_le`)
- [The reciprocal derivative of the principal logarithm on its slit plane](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/LogDeriv.lean#L36 "Complex.hasDerivAt_log") (`Mathlib/Analysis/SpecialFunctions/Complex/LogDeriv`, `Complex.hasDerivAt_log`)

# Measure-preserving transformations

A function from $(X,μ)$ to $(Y,ν)$ is measure preserving when it is measurable and its pushforward of $μ$ equals $ν$.

## Idea

Testing a measurable target set makes this concrete: its $ν$-mass is the $μ$-mass of the set of starting points mapped into it.

## Statements

- [Transporting a measure exactly](transporting-a-measure-exactly.md) — `MeasureTheory.MeasurePreserving`.

## In Mathlib

- [`Mathlib/Dynamics/Ergodic/RadonNikodym`: invariance of the density for two invariant finite measures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/RadonNikodym.lean#L72 "MeasureTheory.MeasurePreserving.rnDeriv_comp_aeEq")

# Radial homeomorphism to the unit ball

For a real seminormed space, the map $x↦x/\sqrt{1+‖x‖^2}$, where division denotes real scalar rescaling, gives a homeomorphism from the entire space onto the open unit ball centred at zero. Its inverse on that ball sends $y$ to $y/\sqrt{1-‖y‖^2}$.

## Idea

Each nonzero vector stays on the same ray. Only its radius changes, so a finite interval of radii can represent arbitrarily large vectors.

## Statements

- [Compressing the entire space into the open unit ball](compressing-the-entire-space-into-the-open-unit.md) (`OpenPartialHomeomorph.univUnitBall`)

## In Mathlib

- [Using a direction and a radius as coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Ball/RadialEquiv.lean#L41 "homeomorphSphereProd") (`Analysis/Normed/Module/Ball/RadialEquiv`)

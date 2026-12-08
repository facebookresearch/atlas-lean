# Suppression boundedness characterizes unconditional bases

A continuous-coordinate Schauder basis in a Banach space is unconditional if and only if its finite suppression projections P_A have one common operator-norm bound.

## Proof sketch

The forward direction is the uniform-bound theorem. Conversely choose a prefix P_Nx close to x. For every finite A containing that prefix, P_Ax−x is bounded by(C+1)||x−P_Nx||; this proves convergence of the finite-subset net.

## Depends on

- [The continuous-coordinate Schauder model](schauder-coordinate-model.md)
- [Unconditional Schauder bases](unconditional-schauder-basis.md)

## Proof depends on

- [Uniform bounds for unconditional suppression projections](unconditional-basis-suppression-projections.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean), GeneralSchauderBasis projection identities and unconditional expansion.

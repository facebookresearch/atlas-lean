# Constant diagrams of connected shape

Let J be a connected category and X an object of a category C. For the constant J-diagram at X, the cone with vertex X and all legs equal to the identity of X is a limit cone.

## Idea

The legs of a cone over a constant diagram agree along arrows. Connectedness propagates that equality across a zigzag, leaving just one leg to choose.

## Statements

- [The identity cone on a connected constant diagram](the-identity-cone-on-a-connected-constant-diagra.md) — `CategoryTheory.Limits.isLimitConstCone`.

## In Mathlib

- [Connectedness from a colimit of singleton types — `CategoryTheory.Limits.Types.isConnected_iff_colimit_constPUnitFunctor_iso_pUnit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/IsConnected.lean#L104 "CategoryTheory.Limits.Types.isConnected_iff_colimit_constPUnitFunctor_iso_pUnit")
- [Connectedness of the wide pullback shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Connected.lean#L23 "CategoryTheory.instIsConnectedWidePullbackShape")
- [Limit cones from pullbacks for a connected shape — `CategoryTheory.Limits.isLimitOfIsPullbackOfIsConnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Connected.lean#L27 "CategoryTheory.Limits.isLimitOfIsPullbackOfIsConnected")

# Discrete condensed objects

Suppose the coherent compact Hausdorff site admits weak sheafification for presheaves valued in $C$. A condensed $C$-object is discrete if it is isomorphic, as a sheaf, to a constant sheaf associated to some object of $C$.

## Idea

Being constant as a sheaf is not the same as taking a single value on every test space as a presheaf: forming the constant sheaf includes sheafification.

## Statements

- [Discrete condensed objects: definition](statement.md) (`Condensed.IsDiscrete`)

## In Mathlib

- [The discrete condensed object functor (`discrete`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/Basic.lean#L44 "Condensed.discrete")
- [Locally constant functions and finite representables (`locallyConstantIsoFinYoneda`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/Colimit.lean#L195 "Condensed.locallyConstantIsoFinYoneda")
- [Locally constant maps and condensed sets (`adjunction`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/LocallyConstant.lean#L332 "CompHausLike.LocallyConstant.adjunction")
- [Discrete condensed modules (`functorToPresheaves`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/Module.lean#L41 "CompHausLike.LocallyConstantModule.functorToPresheaves")

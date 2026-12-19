# Submodules of sheaves of modules

For a module sheaf $M$ on a site, a submodule chooses a submodule in each module of sections, compatible with all restrictions. It also satisfies local membership: if the arrows on which a section restricts into the chosen submodule form a covering sieve, the section itself belongs to the chosen submodule.

## Idea

Restriction stability gives a subpresheaf; local membership is what lets glued sections remain in the submodule.

## Statements

- [Submodules of sheaves of modules — definition](statement.md) (`SheafOfModules.Submodule`)

## In Mathlib

- [For a subpresheaf of modules, only the restriction stability is needed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Presheaf/Submodule.lean#L42 "PresheafOfModules.Submodule")

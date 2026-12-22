# A family of objects covering the terminal sheaf

For a site (C,J), a family Yᵢ of objects covers the top when, for every X in C, the sieve of arrows Z → X whose domain admits a map to at least one Yᵢ covers X.

## Idea

This formulation does not require C to have a terminal object. It asks whether the proposed probes can cover each test object.

## Statements

- [A family of objects covering the terminal sheaf](statement.md) — `CategoryTheory.GrothendieckTopology.CoversTop`.

## In Mathlib

- [If the Xᵢ cover the top in C and a family covers the top in each slice C/Xᵢ, the combined family of domains covers the top in C — `CategoryTheory.GrothendieckTopology.CoversTop.over`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/CoversTop/Over.lean#L27 "CategoryTheory.GrothendieckTopology.CoversTop.over")
- [Detecting an isomorphism of sheaves using a family that covers the top — `CategoryTheory.Sheaf.isIso_of_coversTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/LocalProperties.lean#L35 "CategoryTheory.Sheaf.isIso_of_coversTop")

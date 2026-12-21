# Light condensed objects

For a category $C$, light condensed objects in $C$ are $C$-valued sheaves for the coherent topology on light profinite test spaces in a fixed universe. These are second-countable profinite spaces; finite jointly surjective families generate their coherent topology. Arrows are natural transformations of the underlying presheaves, with pointwise identities and composition.

## Idea

The difference from ordinary condensed objects is the choice of test site. An essentially small site allows its set-valued sheaves to use the same universe as its test spaces.

## Statements

- [Light condensed objects: definition](statement.md) (`LightCondensed`)

## In Mathlib

- [A light condensed object from a sheaf on light profinite sets (`ofSheafLightProfinite`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Explicit.lean#L44 "LightCondensed.ofSheafLightProfinite")
- [Sheafification on light profinite sets (`hasSheafify`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Instances.lean#L35 "LightProfinite.hasSheafify")
- [A small-site model of light condensed objects (`equivSmall`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Small.lean#L29 "LightCondensed.equivSmall")

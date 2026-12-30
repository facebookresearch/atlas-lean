# Arrows tested by local objects

Fix a class $P$ of objects in a category. An arrow $f:X\to Y$ is local for $P$ if, for each $Z$ in $P$, the map $\operatorname{Hom}(Y,Z)\to\operatorname{Hom}(X,Z)$ given by composition with $f$ is bijective.

## Idea

In sets, every map is local when the only test object is a singleton: both hom sets have one element. The choice of test objects determines which differences between source and target are visible.

## Statements

- [Arrows tested by local objects](statement.md) (`CategoryTheory.ObjectProperty.isLocal`).
- [Local arrows between test objects are isomorphisms](local-arrows-between-test-objects.md)
- [Comparison of localizations with nested local objects](comparison-of-localizations-with-nested-local-objects.md)
- [Localizing twice with nested local objects](localizing-twice-with-nested-local-objects.md)

## In Mathlib

- [Local arrows are closed under transfinite composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/BousfieldTransfiniteComposition.lean#L69 "CategoryTheory.ObjectProperty.instIsStableUnderTransfiniteCompositionIsLocal")

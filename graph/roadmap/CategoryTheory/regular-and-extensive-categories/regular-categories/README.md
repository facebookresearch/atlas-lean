# Regular categories

A regular category has finite limits, has a coequalizer of each kernel pair, and has regular epimorphisms stable under pullback. A regular epimorphism is one presented as a coequalizer of some parallel pair.

## Idea

The kernel pair records the identifications made by a map. The coequalizer and pullback conditions allow such identifications to be formed and then transported to a new base.

## Statements

- [Regular categories: definition](statement.md) (`CategoryTheory.Regular`)

## In Mathlib

- [Every epimorphism in a functor category is regular if every epimorphism in the target is regular and the target has pushouts and kernel pairs of epimorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/RegularEpi.lean#L31 "CategoryTheory.Functor.instIsRegularEpiCategoryOfForallEpiHasPullbackOfHasPushouts")

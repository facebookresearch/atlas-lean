# Exactness of filtered colimits

Fix universes for the objects and arrows of the indexing categories. Suppose $C$ has colimits for filtered diagrams of those sizes. It satisfies AB5 at those sizes if for every such filtered category $J$ the colimit functor from $J$-diagrams in $C$ to $C$ preserves finite limits. This condition itself does not require $C$ to be abelian.

## Idea

In sets, two elements represented at different filtered stages are equal in the colimit precisely when they agree at a common later stage. This illustrates why finite compatibility conditions can survive filtered colimits.

## Statements

- [Exactness of filtered colimits: definition](statement.md) — `CategoryTheory.AB5OfSize`.

## In Mathlib

- [Closure of monomorphisms under filtered colimits using AB5](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/Colim.lean#L156 "CategoryTheory.MorphismProperty.instIsStableUnderFilteredColimitsMonomorphismsOfAB5OfSize")
- [Exactness of $J$-shaped colimits passes from $A$ to the functor category $C\to A$ when $A$ has finite limits and $J$-shaped colimits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/FunctorCategory.lean#L28 "CategoryTheory.instHasExactColimitsOfShapeFunctorOfHasFiniteLimits")
- [Exact filtered colimits in an ind-category with finite limits in the original category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/Indization.lean#L36 "CategoryTheory.Limits.instAB5IndOfHasFiniteLimits")
- [Exactness of filtered colimits in sheaf categories under the sheafification hypotheses (`ab5ofSize`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/GrothendieckAxioms/Sheaf.lean#L66 "CategoryTheory.Sheaf.ab5ofSize")

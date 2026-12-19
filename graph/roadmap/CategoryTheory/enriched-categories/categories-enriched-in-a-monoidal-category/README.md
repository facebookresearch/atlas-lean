# Categories enriched in a monoidal category

Let $V$ be a monoidal category with unit $I$. A $V$-enriched category consists of objects, hom-objects $H(x,y)$ of $V$, maps $I\to H(x,x)$, and composition maps $H(x,y)\otimes H(y,z)\to H(x,z)$. Inserting either identity gives the corresponding unitor, and composing three factors in either order gives the same map after reassociation.

## Idea

Composition acts on hom-objects, not just on sets of arrows. Only the monoidal structure of $V$ is needed; $V$ need not be concrete.

## Statements

- [Categories enriched in a monoidal category: definition](statement.md) (`CategoryTheory.EnrichedCategory`)

## In Mathlib

- [Use the braiding of the enriching monoidal category to construct the opposite enrichment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Opposite.lean#L42 "CategoryTheory.EnrichedCategory.opposite")
- [Transport a hom-object along isomorphisms at both endpoints in an enriched ordinary category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/HomCongr.lean#L44 "CategoryTheory.Iso.eHomCongr")

# Categories enriched in a monoidal category: definition

Let $V$ be a monoidal category with unit $I$. A $V$-enriched category consists of objects, hom-objects $H(x,y)$ of $V$, maps $I\to H(x,x)$, and composition maps $H(x,y)\otimes H(y,z)\to H(x,z)$. Inserting either identity gives the corresponding unitor, and composing three factors in either order gives the same map after reassociation.

Source: Mathlib, [`CategoryTheory.EnrichedCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L59 "CategoryTheory.EnrichedCategory").

# Local equivalences are stable under tensor products

Let (C,J) be a site and A a braided monoidal closed category. For every pair of A-valued presheaves assume both the functor-valued enriched hom and the enriched hom in the functor category exist. Then J-local equivalences of A-valued presheaves are stable under tensoring on either side with any presheaf. A local equivalence is a map inducing bijections on maps into every sheaf.

## Idea

An operation on presheaves need not survive inversion of local equivalences. Stability in each variable is what allows tensor products to respect the identifications used in sheafification.

## Statements

- [Local equivalences are stable under tensor products](statement.md) — `CategoryTheory.GrothendieckTopology.W.monoidal`.

## In Mathlib

- [A conservative family of site points gives a separate tensor-stability criterion for concrete coefficients under filtered-colimit and sheafification hypotheses — `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.isMonoidal_W`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/IsMonoidalW.lean#L47 "CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.isMonoidal_W")

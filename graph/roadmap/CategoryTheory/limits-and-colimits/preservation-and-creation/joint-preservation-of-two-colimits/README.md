# Joint preservation of two colimits

For diagrams K₁:J₁ → C₁ and K₂:J₂ → C₂ and a bifunctor G:C₁ × C₂ → D, joint preservation means that, given any colimit cocones for K₁ and K₂, the cocone on the product-indexed diagram (i,j) ↦ G(K₁(i),K₂(j)) obtained by applying G to the two cocones is a colimit cocone.

## Idea

Take two diagrams of sets and use cartesian product as the bifunctor. A pair of elements from their colimits is represented by choosing one stage in each diagram; these stages need not come from a common index.

## Statements

- [Two-variable colimit preservation](two-variable-colimit-preservation.md) — `CategoryTheory.Limits.PreservesColimit₂`.

## In Mathlib

- [The colimiting cofork from a bifunctor — `CategoryTheory.Limits.CokernelCofork.isColimitMapBifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/BifunctorCokernel.lean#L92 "CategoryTheory.Limits.CokernelCofork.isColimitMapBifunctor")

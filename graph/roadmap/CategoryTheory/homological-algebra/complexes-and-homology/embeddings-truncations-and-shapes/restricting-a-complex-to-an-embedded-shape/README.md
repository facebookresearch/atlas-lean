# Restricting a complex to an embedded shape

Let $e:c\to c'$ be an embedding of complex shapes which preserves and reflects their degree relation. For a complex $K$ of shape $c'$ in a category with zero morphisms, its restriction has terms $K_{e(i)}$ and differential from $i$ to $j$ given by the differential of $K$ from $e(i)$ to $e(j)$.

## Idea

Reflection of the relation matters: two retained degrees must not acquire a differential that is forbidden in the smaller shape.

## Statements

- [Restricting a complex to an embedded shape](statement.md) (`HomologicalComplex.restriction`)

## In Mathlib

- Matching both neighbouring degrees gives a homology comparison for the restriction when both homologies exist: [`HomologicalComplex.restrictionHomologyIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/RestrictionHomology.lean#L116 "HomologicalComplex.restrictionHomologyIso").

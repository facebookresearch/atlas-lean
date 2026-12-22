# Opposites reverse the shape of a complex

For a complex $K$ of shape $c$ in a category with zero morphisms, its opposite has the same degree indices in the opposite category, and shape the reverse of $c$. The term at $i$ is the opposite of $K_i$, and its differential from $i$ to $j$ is the opposite of the original differential from $j$ to $i$.

## Idea

A chain diagram becomes a cochain diagram by reversing the arrows. Reindexing the degrees is a different operation.

## Statements

- [Opposites reverse the shape of a complex — definition](statement.md) (`HomologicalComplex.op`)

## In Mathlib

- [Combine passage to the opposite with integer reindexing in cochain complexes (`CochainComplex.opEquivalence`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/CochainComplexOpposite.lean#L79 "CochainComplex.opEquivalence")

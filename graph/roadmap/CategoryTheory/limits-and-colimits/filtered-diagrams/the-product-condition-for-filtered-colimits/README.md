# The product condition for filtered colimits

Let $C$ admit products indexed by a type $S$, and fix a universe $w$. The product condition of shape $S$ says: given a family of diagrams $F_s:J_s\to C$ indexed by $w$-small filtered categories and a colimit cocone on each, their product cocone is a colimit cocone on the diagram $(j_s)_s\mapsto\prod_s F_s(j_s)$ indexed by $\prod_s J_s$.

## Idea

The indexing categories can differ in each coordinate. A stage of the product diagram chooses one stage in every coordinate, not a single stage shared by all of them.

## Statements

- [The product condition for filtered colimits](the-product-condition-for-filtered-colimits.md) — `CategoryTheory.Limits.IsIPCOfShape`.

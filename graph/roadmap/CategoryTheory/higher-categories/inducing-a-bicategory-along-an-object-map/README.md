# Inducing a bicategory along an object map

Given a bicategory $C$ and a function $F:B\to C$ from a type, the induced bicategory has objects $B$. Its hom-category from $x$ to $y$ copies the 1-cells and 2-cells from $F(x)$ to $F(y)$. Identities, composites, whiskering, associators and unitors are inherited from $C$.

## Idea

No action of $F$ on arrows is an input: the construction supplies the arrows and all of their coherence data by looking at the images of the endpoints.

## Statements

- [Inducing a bicategory along an object map](statement.md) (`CategoryTheory.Bicategory.InducedBicategory.bicategory`)

# Read-once selector evaluation

At height one, return the bottom bit. At each higher node, use the routing bit to select
the left child on false and the right child on true, and return the selected child's value.
All nodes occupy distinct input positions.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.25, p. 87, asks about a complete read-once tree with opposite labels below each bottom query. The concrete selector evaluator is defined here.

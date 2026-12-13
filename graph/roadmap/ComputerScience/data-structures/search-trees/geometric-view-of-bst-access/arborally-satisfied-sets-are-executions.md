# Arborally satisfied supersets are realized by offline BST executions

For every arborally satisfied superset $Y$ of an access sequence $X$, there is an offline BST execution on $X$, starting from a suitable initial tree, that touches exactly the keys $\{a : (a, t) \in Y\}$ at each time $t$; its cost in the touched-node model is $|Y|$.

## Expansion

Statement prerequisites:

- [Arborally satisfied point sets](arborally-satisfied-set.md)
- [Arborally satisfied superset of an access sequence](is-arborally-satisfied-superset.md)
- [Point set of an access sequence and touched set of a BST execution](access-point-set.md)

## Sources

- Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane, Mihai Pătraşcu, "The Geometry of Binary Search Trees", SODA (2009).

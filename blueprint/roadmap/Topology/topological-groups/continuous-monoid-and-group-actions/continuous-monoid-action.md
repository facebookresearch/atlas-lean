# Continuous actions in compactly generated spaces

A continuous monoid action is jointly continuous and obeys the identity and composition laws.

Let $G$ be a compactly generated topological monoid, and let $X$ and $Y$ be compactly generated Hausdorff spaces. A continuous left $G$-action on $X$ is a jointly continuous map $(g,x)\mapsto gx$ satisfying

$$
1x=x,\qquad g(hx)=(gh)x.
$$


A continuous right $G$-action on $Y$ is a jointly continuous map $(y,g)\mapsto yg$ satisfying

$$
y1=y,\qquad (yg)h=y(gh).
$$


The action spaces $X$ and $Y$ have no chosen basepoint as part of these data.

The products $G\times X$ and $Y\times G$ are compactly generated.

## Depends on

- [Compactly generated topological monoids](topological-monoid.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [May’s iterated-loop-space point-set conventions](../../algebraic-topology/homotopy-theory/based-spaces-and-maps/homotopy-products-and-retracts/compactly-generated-based-conventions.md)

## Sources

- J. Peter May, Classifying spaces and fibrations, Memoirs of the American Mathematical Society 1, no. 155 (1975). — [source edition](https://www.math.uchicago.edu/~may/BOOKS/Classifying.pdf), §7, p. 31: topological monoids and action spaces in the compactly generated category U.
- J. Peter May, The Geometry of Iterated Loop Spaces, Lecture Notes in Mathematics 271, Springer, 1972. — [source edition](https://www.math.uchicago.edu/~may/BOOKS/gils.pdf), §1, p. 2, compactly generated Hausdorff spaces and products.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean), SemigroupAction and MulAction, lines 102–104 and 120–135; left-action laws.

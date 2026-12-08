# The homotopy category of a simplicial set

Let $X$ be a simplicial set. The objects of $hX$ are in canonical bijection with the
vertices $X_0$. Its morphisms are classes of finite composable paths of directed
1-simplices. Degenerate 1-simplices act as identities. Each 2-simplex with edges
$e_{01}$, $e_{12}$ and $e_{02}$ imposes the relation
$e_{12}\circ e_{01}=e_{02}$, and composition is induced by concatenation of paths.
Thus the construction depends only on the 2-truncation of $X$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `SSet.HomotopyCategory`, the category obtained from the 2-truncation; `SSet.Truncated.HomotopyCategory`, its quotient-category construction; and `SSet.OneTruncation₂.HoRel₂`, the triangle relations. [Fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean), module description, lines 231–245 and 531–533; `SSet.HomotopyCategory.objEquiv` for the object bijection.

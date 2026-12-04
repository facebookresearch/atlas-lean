---
declaration: def
---

# The homotopy category from two-truncated simplex data

Let $V$ be a two-truncated simplicial set. The objects of $hV$ are in canonical
bijection with its vertices $V_0$. Morphisms are classes of finite composable
paths of directed $1$-simplices. Degenerate $1$-simplices act as identities, and
each $2$-simplex with edges $e_{01}$, $e_{12}$ and $e_{02}$ imposes the relation
$e_{12}\circ e_{01}=e_{02}$. Composition is induced by concatenation of paths.

For a simplicial set $X$, its homotopy category is defined by
$hX=h(\operatorname{trunc}_2 X)$. Thus its objects are in canonical bijection with
$X_0$, its morphisms and triangle relations have the path description above, and
the construction depends only on the $2$-truncation of $X$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `SSet.Truncated.HomotopyCategory`, whose definition derives `Category` on the quotient of the free category on the underlying reflexive quiver by the triangle relations, and `SSet.OneTruncation₂.HoRel₂`; `SSet.HomotopyCategory` is the full simplicial-set specialization by definition. [Fixed source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean), lines 176–220, 232–247, 254–300 and 531–555.

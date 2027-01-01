# Two stages of adjunctibility by mates

Let $f:a\to b$ be a $k$-cell in a fibrant complete $N$-fold Segal space, with
$1\le k$ and $k+2\le N$. Work in the iterated hom object $H$ in which $f$ is a
one-cell. Having a left or a right adjoint here means a single adjunction on
that side, including both triangles.

The following three conditions are equivalent:

1. $A_2(f)$ holds: $f$ has iterated adjoints in both directions and every unit
   and counit in the chain has iterated adjoints in both directions.
2. There is an adjunction $l\dashv f$ whose unit $1_b\Rightarrow f\circ l$
   and counit $l\circ f\Rightarrow 1_a$ each have both a left and a right adjoint.
3. There are adjunctions $l\dashv f\dashv r$ for which all four units and counits
   have left adjoints. Besides the two cells in (2), these are the unit
   $1_a\Rightarrow r\circ f$ and counit $f\circ r\Rightarrow 1_b$.

Test the two cells based at $a$ in $H(a,a)$ and those based at $b$ in $H(b,b)$.
The equivalence also holds with left and right interchanged: use $f\dashv r$
in (2) and require right adjoints for all four cells in (3).

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Recursive hom objects and parallel cells](recursive-hom-objects.md)
- [Recursive adjunctibility of a cell](recursive-adjunctibility.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)

## Proof depends on

- [Comparison of adjoints at a fixed cell](adjoint-choice-comparison.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Adjoint equivalence in a bicategory](../bicategorical-prerequisites/adjoint-equivalences.md)
- [Mate equivalence in a bicategory](../bicategorical-prerequisites/mates.md)
- [Mates preserve horizontal pasting](../bicategorical-prerequisites/mates-horizontal-pasting.md)
- [Mates preserve vertical pasting](../bicategorical-prerequisites/mates-vertical-pasting.md)

## Sources

- T. Johnson-Freyd and C. Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3), *Advances in Mathematics* 307 (2017), author version v3, §7 (p. 37) for the endpoints of both adjunctions and Lemma 7.11 with its proof (p. 41) for the three tests, including the reversed version.

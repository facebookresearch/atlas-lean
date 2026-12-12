# Color-matched square jigsaw tilings

A jigsaw piece is a unit square with a color on each of its four edges. The palette is $C=\{0,1,\ldots,c,\bar 1,\ldots,\bar c\}$. A tiling of a finite polyomino region $R$ by a finite set $S$ of pieces uses as many copies of each type as needed. Each copy may be translated and rotated by any multiple of a quarter-turn (the proof of Lemma 3 aligns the pieces by rotation); the source does not say whether a piece may be reflected. At every interior edge the two colors must be $i$ and $\bar i$ for some $1\le i\le c$. Every edge on the boundary of $R$ must have color $0$. In particular, two zeros do not match across an interior edge.

The decision problem gives $S$, not $R$: it asks whether *some* nonempty region has such a tiling. The matching rule does not itself require the region to be rectangular.

## Remarks

In [ordinary Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), adjacent colors are equal. The [undecidability of tiling the plane](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md) concerns the whole lattice, not a finite region with a prescribed boundary color.

## Sources

- M. Banbara, S. Minato, H. Ono and R. Uehara, “On the Computational Complexity of Generalized Common Shape Puzzles”, [SOFSEM 2024](https://doi.org/10.1007/978-3-031-52113-3_4), pp. 55–68. [arXiv:2305.10749v1](https://arxiv.org/abs/2305.10749v1), §4.1, pp. 5–6: the palette and the Input/Output definition immediately before Lemma 3; Figure 3 and the opening alignment argument in the proof of Lemma 3 on p. 6.

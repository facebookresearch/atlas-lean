# Eleven jigsaw pieces force a rectangle

There is a fixed set of eleven square jigsaw pieces with the following property. Copies are placed as in [Color-matched square jigsaw tilings](color-matched-square-jigsaws.md). A polyomino region $R$ has a color-matched tiling by copies of these pieces, with color $0$ precisely on its boundary, if and only if $R$ is a rectangle whose width and height are both at least three.

## Depends on

- [Color-matched square jigsaw tilings](color-matched-square-jigsaws.md)

## Proof depends on

None.

## Proof sketch

Figure 3 gives four corners, two types along the top, two along the left, one along each of the other two sides, and one interior piece. The top and left sides begin at the upper-left corner with a primed color. Each needs a piece that changes this to an unprimed color before the next corner; the remaining length can be filled by repeating an unprimed side piece. The interior piece repeats in rows and columns. This fills every rectangle of the stated dimensions, including the $3\times3$ case.

Conversely, the horizontal and vertical colors align the pieces. The primed and unprimed colors cannot match directly to close a side of length two. The proof in the arXiv version then notes that the two colors of the interior piece lie exactly on the edges that touch no vertex of the boundary. For a corner of 270 degrees it asserts, without an argument, that one of the corner pieces would have to be placed inside the region, so that color $0$ would lie inside. The proof ends there.

## Sources

- M. Banbara, S. Minato, H. Ono and R. Uehara, “On the Computational Complexity of Generalized Common Shape Puzzles”, [SOFSEM 2024](https://doi.org/10.1007/978-3-031-52113-3_4), pp. 55–68 (not read; unverified). [arXiv:2305.10749v1](https://arxiv.org/abs/2305.10749v1) (2023), §4.1, p. 6, Lemma 3, Figure 3 and its proof.

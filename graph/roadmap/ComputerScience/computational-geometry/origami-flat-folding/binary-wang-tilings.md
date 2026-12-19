# Binary Wang tilings

A binary Wang prototile has five colors, not necessarily distinct. Their positions on a horizontal $2\times 1$ rectangle are the top, left, right, left half of the bottom and right half of the bottom, in that order. A tile set $T$ is a finite set of these ordered five-tuples.

The rectangles to be colored come from either of two subdivisions:

- In the square binary tiling, start with the unit square. At each step take the upper half of each remaining square as a tile and divide its lower half into two squares for the next step. The bottom side of the unit square is a limiting boundary, not a row of tiles.
- A half-plane binary tiling extends this subdivision to the upper half-plane $y>0$, with the unit square based on $y=0$. Its tiles are images of the top rectangle under positive dilations about the origin and horizontal translations. Each vertical side meets a whole side of an equal-sized neighbor, and each bottom half-edge meets the top of a tile of half the linear size. Every tile now has a neighbor above its top edge as well.

For any collection of tiles in one subdivision, a *binary Wang tiling* by $T$ assigns an element of $T$ to each tile. The colors on both sides of every shared edge must agree. Only edges shared within the collection impose conditions. In particular, there is no prescribed color at the top or sides of the square. The empty collection admits the empty assignment, and an empty $T$ permits no assignment on a nonempty collection.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Eppstein, [*Computational Complexities of Folding*](https://arxiv.org/pdf/2410.07666v1), arXiv:2410.07666v1 (2024), §6.3, pp. 24–25 and Fig. 19 (subdivision), §6.8, pp. 34–35 and Fig. 27 (prototiles, matching and half-plane extensions). The [arXiv listing](https://arxiv.org/abs/2410.07666v1) gives the journal reference [*Journal of Information Processing* 33 (2025), 954–973](https://doi.org/10.2197/ipsjjip.33.954) (not read; unverified).
- Eppstein, §6.8, p. 34 and reference [39], credits the binary Wang problem to Jarkko Kari, [*The Tiling Problem Revisited (Extended Abstract)*](https://doi.org/10.1007/978-3-540-74593-8_6), MCU 2007, LNCS 4664, pp. 72–79 (not read; unverified).

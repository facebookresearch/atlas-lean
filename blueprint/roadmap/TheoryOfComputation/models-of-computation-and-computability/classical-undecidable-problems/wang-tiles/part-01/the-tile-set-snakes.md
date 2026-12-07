# The tile set SNAKES and its plane-filling property

There is a finite set of [Wang tiles](../part-02/wang-tiles-and-valid-tilings.md), *SNAKES*, each tile carrying in addition an arrow pointing to one of its four
neighbours, with the following properties. SNAKES is aperiodic. In any tiling of the plane by SNAKES, valid or not, the arrows define
paths, the successor of a tile being the neighbour its arrow points to; if a path $P$ continues indefinitely and the tiling is valid
at every tile that $P$ visits, then for every $N \ge 1$ the path visits all tiles of some $N \times N$ square (plane-filling property). The
paths are forced to follow the Hilbert curve. SNAKES is the tool behind the undecidability of reversibility of two-dimensional
cellular automata.

## Depends on

- [Wang tiles and valid tilings](../part-02/wang-tiles-and-valid-tilings.md)

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005: Section 2.8, the last two paragraphs (the tile set SNAKES and its plane-filling property, crediting J. Kari, *Journal of Computer and System Sciences* 48 (1994)).

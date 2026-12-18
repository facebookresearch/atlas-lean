# Packing axis-parallel unit squares in a simple polygon

Let $P$ be the closed region bounded by a [simple polygon](../../polygons-and-triangulations/simple-polygons.md) whose vertices have rational coordinates, and let $k \ge 0$ be an integer. A *packing* of $k$ unit squares in $P$ is a set of $k$ axis-parallel closed unit squares $[x, x+1] \times [y, y+1]$, $x, y \in \mathbb{R}$, with pairwise disjoint interiors, each contained in $P$. The squares may not be rotated. The *unit-square packing problem for simple polygons* asks, given $P$ by its vertex coordinates and $k$, all written in binary, whether $P$ has a packing of $k$ unit squares.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)

## Sources

- [The Open Problems Project, problem 56](https://topp.openproblem.net/p56), source file `Problems/P.000056` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("deciding whether a given number of axis-parallel unit squares can be packed into a simple polygon (without holes)").
- M. Abrahamsen and J. Stade, "Hardness of packing, covering and partitioning simple polygons with unit squares", *SIAM Journal on Computing* 55(5), FOCS24-29–FOCS24-84, doi:[10.1137/24M171824X](https://doi.org/10.1137/24M171824X); conference version in *Proceedings of the 65th IEEE Symposium on Foundations of Computer Science* (FOCS 2024), pp. 1355–1371, doi:10.1109/FOCS61266.2024.00087; locators are to the full version arXiv:2404.09835v2, <https://arxiv.org/abs/2404.09835v2>: §1 ("decide if $k$ axis-aligned unit squares can be placed in a given polygon $P$ without overlap").

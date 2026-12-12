# Packing axis-parallel unit squares in a polygon

Let $P$ be the closed region bounded by a [simple polygon](../../polygons-and-triangulations/simple-polygons.md) whose vertices have rational coordinates, and let $k \ge 0$ be an integer. A *packing* of $k$ unit squares in $P$ is a set of $k$ axis-parallel closed unit squares $[x, x+1] \times [y, y+1]$, $x, y \in \mathbb{R}$, with pairwise disjoint interiors, each contained in $P$. The squares may not be rotated. The *unit-square packing problem for simple polygons* asks, given $P$ by its vertex coordinates and $k$, all written in binary, whether $P$ has a packing of $k$ unit squares.

The hardness results concern a subclass of containers. A polygon is *orthogonal* when each of its edges is horizontal or vertical. It is *orthogonally convex* when its intersection with every horizontal or vertical line is connected; an orthogonally convex polygon is simple. Its vertices have *half-integer coordinates* when every vertex coordinate is an integer multiple of $1/2$.

## Depends on

- [Simple polygons](../../polygons-and-triangulations/simple-polygons.md)

## Sources

- [The Open Problems Project, problem 56](https://topp.openproblem.net/p56), source file `Problems/P.000056` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("deciding whether a given number of axis-parallel unit squares can be packed into a simple polygon (without holes)").
- M. Abrahamsen and J. Stade, "Hardness of packing, covering and partitioning simple polygons with unit squares", *SIAM Journal on Computing*, doi:[10.1137/24M171824X](https://doi.org/10.1137/24M171824X); conference version in *Proceedings of the 65th IEEE Symposium on Foundations of Computer Science* (FOCS 2024); full version arXiv:2404.09835v2, <https://arxiv.org/abs/2404.09835v2>: §1 ("decide if $k$ axis-aligned unit squares can be placed in a given polygon $P$ without overlap"; "A polygon $P$ is orthogonally convex if, for any vertical or horizontal line $\ell$, the intersection $P \cap \ell$ is connected. Note that an orthogonally convex polygon is necessarily simple").

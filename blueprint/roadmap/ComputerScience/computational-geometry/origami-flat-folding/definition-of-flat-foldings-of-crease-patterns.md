# Definition of flat foldings of crease patterns

This page fixes what it means to fold a crease pattern flat. It covers how a region of the plane with isolated straight creases maps back onto the plane, and how the stacked layers must be ordered so that a nearby non-self-intersecting embedding in space realizes them.

**Definition (Eppstein).** A *crease pattern* $P$ is a subset of the plane together with a system of (possibly infinitely many) *creases*, open line segments, rays or lines, each of which has an open neighborhood within which it is the only crease. A *local flat folding* of $P$ is a continuous map $\varphi$ from $P$ to the plane that is an isometry on every open subset meeting no crease, and that identifies the two points of each pair of mirror images across $c$ in every open subset containing a single crease $c$. The images of the creases partition the plane into *cells*; the *ply* of a cell is the number of its preimages. A *layering* chooses, for each cell, a vertical order of its preimages. A *flat folding* is a local flat folding with a layering such that, for every $\varepsilon > 0$, the layering is consistent with a topological embedding of $P$ in three-dimensional space that is $\varepsilon$-close to the local flat folding. Here *$\varepsilon$-close* means that there is a local flat folding of $P$ into a plane in space such that, for every point of $P$, its images under the embedding and under that local flat folding are at distance at most $\varepsilon$; moreover, every line perpendicular to that plane through a point of the plane at distance more than $\varepsilon$ from every crease meets each preimage of a cell in exactly one point. The order of these intersection points along such a line is the vertical order of the layering. In a *labeled* crease pattern each crease is marked as a mountain or valley fold, and the layering must respect the labels; in an *unlabeled* one either fold direction is allowed. $P$ is *flat-foldable* if it has a flat folding.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Eppstein, "Computational Complexities of Folding", Journal of Information Processing 33, pp. 954–973, 2025, <https://doi.org/10.2197/ipsjjip.33.954>; read in arXiv:2410.07666v1, <https://arxiv.org/abs/2410.07666v1>: Section 2 ("Preliminaries: Finite and infinite flat foldings"), where crease patterns, local flat foldings, cells, ply, layerings and flat foldings are defined, in the numbering of that version.

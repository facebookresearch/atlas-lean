# Harary-Harborth Minimal Perimeter of Polyhexes

A benzenoid with $h$ hexagons has perimeter at least $2\lceil\sqrt{12h-3}\,\rceil$, with equality attained for every $h$; equivalently it has at most $2h+1-\lceil\sqrt{12h-3}\,\rceil$ internal vertices.

A benzenoid graph $B$ is the plane graph formed by a cycle $Z$ of the regular hexagonal lattice together with all lattice vertices and edges lying on or inside $Z$; its bounded faces are the $h\ge 1$ lattice hexagons enclosed by $Z$. The perimeter $p(B)$ is the length of $Z$ (its number of edges, equal to its number of vertices), and $n_i(B)$ is the number of internal vertices, those not on $Z$.

Theorem. For every integer $h\ge 1$ and every benzenoid graph $B$ with $h$ hexagons,

$$
p(B)\ge 2\left\lceil\sqrt{12h-3}\,\right\rceil,
$$

and for every $h\ge 1$ some benzenoid with $h$ hexagons attains equality. Equivalently, $n_i(B)\le 2h+1-\lceil\sqrt{12h-3}\,\rceil$ for every such $B$, with equality attained for every $h$.

## Context

Minimal-perimeter benzenoids are the most compact pericondensed hydrocarbons, such as coronene and circumcoronene, and they mark the boundary of Dias' formula periodic table: they maximize internal carbons and minimize hydrogens for a given number of rings. The result is the hexagonal-lattice isoperimetric inequality.

## Depends on

- [Benzenoid Vertex and Edge Count Identities](benzenoid-invariant-identities.md)

## Proof depends on

- [Benzenoid Vertex and Edge Count Identities](benzenoid-invariant-identities.md)

## Expansion

The two forms are equivalent because the perimeter is $n-n_i=4h+2-2n_i$ by the benzenoid count identities, so $p\ge 2\lceil\sqrt{12h-3}\,\rceil$ is the same as $n_i\le 2h+1-\lceil\sqrt{12h-3}\,\rceil$. The lower bound is the Harary-Harborth isoperimetric inequality for hexagonal animals: compressing an animal row by row along the three lattice directions never increases the perimeter, which reduces to near-hexagonal shapes whose perimeter can be computed and compared with $\sqrt{12h-3}$. For the upper bound one builds spiral benzenoids by adding hexagons around a central hexagon layer by layer and computes that their perimeter equals $2\lceil\sqrt{12h-3}\,\rceil$ for every $h$. Prerequisites: lattice coordinates for hexagonal cells and perimeter counting, compression operations preserving cell number and simple connectivity, the extremal computation with careful ceiling arithmetic, and the spiral construction with its perimeter formula.

## Sources

- I. Gutman, S. J. Cyvin, Introduction to the Theory of Benzenoid Hydrocarbons, Springer (1989), Ch. 2. [doi:10.1007/978-3-642-87143-6](https://doi.org/10.1007/978-3-642-87143-6)

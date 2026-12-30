# Reciprocal sign epistasis, multiple peaks and the small-face limitation

Let $L\ge1$ be an integer and $f:\{0,1\}^L\to\mathbb R$ have distinct
values. Neighbors differ at one locus; a peak exceeds all its neighbors.
For a two-dimensional face based at $g$, put
$a=f(g)$, $b=f(g^i)$, $c=f(g^j)$ and $d=f(g^{ij})$, where $i\ne j$ and
superscripts toggle coordinates. The interaction contrast is
$\epsilon=d-b-c+a$. Call $\epsilon\ne0$ without either sign reversal pure
magnitude epistasis. Sign reversal for locus $i$ means
$(b-a)(d-c)<0$; for locus $j$ it means $(c-a)(d-b)<0$.
Reciprocal sign epistasis means both inequalities.

1. On a full two-locus square, reciprocal sign epistasis is equivalent to
   two peaks, necessarily at opposite corners.
2. In any dimension, two or more peaks imply reciprocal sign epistasis on
   some two-dimensional face.
3. Reciprocal sign epistasis on a face does not imply multiple peaks of a
   higher-dimensional landscape. For a three-cube with coordinates $(x,y,z)$,
   use
   $f(000)=3,f(100)=0,f(010)=1,f(110)=2$ and
   $f(001)=4,f(101)=5,f(011)=6,f(111)=7$.
   The $z=0$ face has reciprocal sign epistasis, but $111$ is the only peak
   of the full cube. The example extends to every $L>3$ by adding the
   positive term $8\sum_{j=4}^L2^{j-4}x_j$.

## Depends on

- [Hypercube graph](../../../../GraphTheory/extremal-graph-theory/tur-n-problems-in-the-hypercube/hypercube-graph.md)

## Proof depends on

- [Vertices of the path extracted from a walk](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/vertices-of-the-path-extracted-from-a-walk.md)

## Expansion

- The opposite-corner criterion for two peaks on a square.
- Existence of a simple path with maximal minimum label between distinct peaks.
- The opposite peaks of the square at the minimum of such a path.
- Failure of the converse in every dimension at least three.

## Sources

The finite-cube results are derived here. The following credit concerns only the necessity statement.

- F. J. Poelwijk, S. Tănase-Nicola, D. J. Kiviet and S. J. Tans, "Reciprocal sign epistasis is a necessary condition for multi-peaked fitness landscapes", Journal of Theoretical Biology 272 (2011), 141–144, <https://doi.org/10.1016/j.jtbi.2010.12.015>, abstract (not read; unverified).

# The touch chord, the median and the inradius to a side concur

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let the incircle, with center $I$, touch $BC$, $CA$, $AB$ at $D$, $E$, $F$ respectively, and let $M$ be the midpoint of $BC$. Then some point lies on all three lines $EF$, $DI$ and $AM$.

When $|AB| = |AC|$ the lines $DI$ and $AM$ coincide (then $D = M$) and the statement says only that $EF$ meets that line, which it does since $EF$ is then perpendicular to it. Otherwise the three lines are distinct and the statement is a concurrence.

## Proof sketch

Let $N$ be the common point of $DI$ and $EF$, and let the parallel to $BC$ through $N$ meet $AB$ and $AC$ at $P$ and $Q$. The projections of $I$ to the sides of the triangle $APQ$ are $F$, $N$ and $E$, which are collinear, so by the converse direction of the Simson–Wallace theorem $I$ lies on the circumcircle of $APQ$; since $AI$ bisects the angle at $A$, $|PI| = |QI|$, and so $|PN| = |QN|$. The homothety at $A$ that maps $PQ$ to $BC$ then maps $N$ to $M$.

## Depends on

None among the graph's pages: the statement uses only the incircle and its center, which it names, and the touch points and the midpoint of a side, which it defines.

## Proof depends on

- [Simson–Wallace theorem](../pedal-and-orthic-triangles/simson-line.md)

## Sources

- Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes, 2007, Lemma 7 (concurrent lines from the incircle), https://yufeizhao.com/olympiad/geolemmas.pdf.

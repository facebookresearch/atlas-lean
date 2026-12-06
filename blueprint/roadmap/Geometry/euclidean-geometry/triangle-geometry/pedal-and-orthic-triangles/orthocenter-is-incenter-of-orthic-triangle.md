# The orthocenter of an acute triangle is the incenter of its orthic triangle

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Suppose that all three angles of the triangle are less than $\pi/2$. Let $D$, $E$, $F$ be the feet of the altitudes from $A$, $B$, $C$, the orthogonal projections of each vertex to the line through the other two, and let $H$ be the orthocenter, the common point of the three altitudes. Then $D$, $E$, $F$ are affinely independent, and $H$ is the incenter of the triangle $DEF$: it lies in its interior and on the internal bisectors of its three angles, so that

$$
\angle EDH = \angle HDF, \qquad \angle FEH = \angle HED, \qquad \angle DFH = \angle HFE.
$$

The hypothesis is needed. For a right angle at $A$ two of the feet equal $A$ and the orthic triangle is degenerate. For an obtuse angle at $A$ the triangle $DEF$ is also the orthic triangle of the acute triangle $HBC$, whose orthocenter is $A$, so the incenter of $DEF$ is $A$ and $H$ is one of its excenters.

## Proof sketch

The proof is an angle chase in the cyclic quadrilaterals $BCEF$, $CAFD$ and $ABDE$, each with two right angles over a side, and $AFHE$, $BDHF$, $CEHD$; the circles come from Thales' theorem, and the inscribed angle theorem then equates the angles; both are Mathlib results, the latter in oriented form, listed in the [triangle geometry reading guide](../reading-guide.md).

## Depends on

None among the graph's pages: the statement uses only the feet of the altitudes and the orthocenter, which it defines, and the incenter of a triangle, which it names and characterizes.

## Proof depends on

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §253 d, p. 163, https://archive.org/details/bwb_P9-AFM-481.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Fact 7.3.2, p. 59, where the hypothesis that the triangle is acute is left implicit, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Wikipedia, *Orthocenter*, revision 1368357951, section on the orthic triangle, https://en.wikipedia.org/w/index.php?title=Orthocenter&oldid=1368357951.

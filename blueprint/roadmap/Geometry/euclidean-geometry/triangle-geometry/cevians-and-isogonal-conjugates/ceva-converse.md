# Converse of Ceva's theorem

Let $A$, $B$, $C$ be affinely independent points of a real affine plane. For distinct points $X$ and $Y$ and a point $Z \ne Y$ of the line $XY$, write $\overline{XZ}/\overline{ZY}$ for the signed ratio, the unique real number $\lambda$ with $Z - X = \lambda (Y - Z)$. Let $D$ be a point of the line $BC$ with $D \ne C$, $E$ a point of the line $CA$ with $E \ne A$, and $F$ a point of the line $AB$ with $F \ne B$, and suppose that

$$
\frac{\overline{AF}}{\overline{FB}} \cdot \frac{\overline{BD}}{\overline{DC}} \cdot \frac{\overline{CE}}{\overline{EA}} = 1.
$$

Then the three lines $AD$, $BE$ and $CF$ either pass through one common point or are pairwise parallel.

The product condition forces $D \ne B$, $E \ne C$ and $F \ne A$, since a vanishing factor would make the product $0$, so the three lines are well defined. Both conclusions occur: the midpoints of the sides give three medians through the centroid, while for $D$ the midpoint of $BC$, $E = 2A - C$ and $F = 2A - B$ the ratios are $1$, $-2$ and $-1/2$ and the three lines are all parallel to $D - A$. No Euclidean structure is used.

The forward direction, that concurrent cevians satisfy the product condition, is Ceva's theorem in Mathlib, listed in the [triangle geometry reading guide](../reading-guide.md).

## Proof sketch

Johnson proves the converse with the parallel case included (§215): if no two of the three lines meet, they are concurrent at infinity, that is, pairwise parallel; otherwise he joins the third vertex to the common point of the other two lines and applies Ceva's theorem (§214). In his notation the triangle is $A_1A_2A_3$ and the points on the sides are $P_1$, $P_2$, $P_3$, in the roles of $A$, $B$, $C$ and $D$, $E$, $F$; his ratios $\overline{P_1A_2}/\overline{P_1A_3}$ are the negatives of the ratios here, so his product $-1$ is the product $1$ of the statement. Kedlaya states the same converse with both alternatives (Theorem 5.1.1). In the notation of the statement: if two of the lines, say $BE$ and $CF$, meet at a point $Q$, the line $AQ$ is not parallel to $BC$: if it were, a coordinate computation gives $\frac{\overline{AF}}{\overline{FB}} \cdot \frac{\overline{CE}}{\overline{EA}} = -1$, so the hypothesis would force $\overline{BD}/\overline{DC} = -1$, which no point satisfies. So $AQ$ meets $BC$ at a point $D'$, Ceva's theorem (Mathlib, listed in the [triangle geometry reading guide](../reading-guide.md)) gives the product condition for $D'$, the ratios $\overline{BD}/\overline{DC}$ and $\overline{BD'}/\overline{D'C}$ agree, and $D = D'$. If no two of the lines meet, they are pairwise parallel.

## Expansion

Statement prerequisites:

None among the graph's pages: the statement uses only points, lines and signed ratios of an affine plane, defined in its opening.

Proof prerequisites:

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, Boston, 1929, §§214–215, pp. 145–146, https://archive.org/details/bwb_P9-AFM-481.
- Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Theorem 5.1.1, p. 41, https://kskedlaya.org/geometryunbound/gu-060118.pdf.
- Wikipedia, *Ceva's theorem*, revision 1379377640, section on the converse, https://en.wikipedia.org/w/index.php?title=Ceva%27s_theorem&oldid=1379377640.

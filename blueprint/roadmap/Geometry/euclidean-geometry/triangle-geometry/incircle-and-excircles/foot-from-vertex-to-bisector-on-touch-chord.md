# The foot of the perpendicular from one vertex to the bisector at another lies on the touch chord at the third

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let the incircle, with center $I$, touch $BC$, $CA$, $AB$ at $D$, $E$, $F$ respectively. Then the line $CI$ meets the line $EF$ in a single point $T$, and

$$
\angle BTC = \frac{\pi}{2}.
$$

Equivalently, the foot of the perpendicular from $B$ to the line $CI$ lies on the touch chord $EF$ at $A$: since $T \ne C$, the right angle at $T$ says exactly that $T$ is that foot. The lines $CI$ and $EF$ are not parallel, since $EF$ is perpendicular to $AI$ and $\angle AIC = \pi/2 + \angle ABC/2 > \pi/2$; and $T \ne B$, $T \ne C$, because the line $EF$ meets the lines $AB$ and $CA$ only at $F$ and $E$. The source proves at the same time that $T$, $I$, $D$, $B$ and $F$ lie on one circle, and that $T$ lies on the line through the midpoints of $AB$ and $BC$.

## Proof sketch

The source's proof is an angle chase placing $T$ on the circle through $B$, $I$, $D$ and $F$, which is the circle with diameter $BI$ since $\angle BDI = \angle BFI = \pi/2$, followed by $\angle BTC = \angle BTI = \angle BFI = \pi/2$. Thales' theorem and the inscribed angle theorem that this uses are Mathlib results, the latter in oriented form, listed in the [triangle geometry reading guide](../reading-guide.md).

## Depends on

None among the graph's pages: the statement uses only the incircle and its center, which it names, and the touch points, which it defines.

## Proof depends on

None among the graph's pages; the proof sketch above names the classical facts and the Mathlib results the proof uses.

## Sources

- Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes, 2007, Lemma 8 (more circles around the incircle), https://yufeizhao.com/olympiad/geolemmas.pdf.

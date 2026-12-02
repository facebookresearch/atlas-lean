# The diameter of the incircle through a touch point

Let $A$, $B$, $C$ be affinely independent points of a two-dimensional real Euclidean affine space, so that $ABC$ is a nondegenerate triangle. Write $|XY|$ for the distance between points $X$ and $Y$, $\angle XYZ \in [0, \pi]$ for the unoriented angle at $Y$ between distinct points $X \ne Y \ne Z$, and $a = |BC|$, $b = |CA|$, $c = |AB|$ for the side lengths. Let the incircle touch $BC$ at $D$, and let $E$ be the point of the incircle diametrically opposite $D$. Then the line $AE$ meets the line $BC$ in a single point $F$, the point where the excircle opposite $A$ touches $BC$, and

$$
|BD| = |CF|.
$$

The point $E$ differs from $A$ because $A$ lies outside the incircle.

## Proof sketch

The homothety centered at $A$ with ratio the exradius over the inradius maps the incircle to the excircle opposite $A$, since both are tangent to the lines $AB$ and $AC$ with centers on the internal bisector at $A$. It maps the tangent to the incircle at $E$, which is parallel to $BC$, to the line $BC$, so it maps $E$ to the touch point $F$. Then $|BD| = s - b = |CF|$, where $s = (a + b + c)/2$, by the two tangent-length results.

## Depends on

None among the graph's pages: the statement uses only the incircle and the excircle opposite $A$, which it names, and the touch point $D$ and the antipodal point $E$, which it defines.

## Proof depends on

- [Tangent lengths of the incircle](incircle-tangent-lengths.md)
- [Tangent lengths of an excircle](excircle-tangent-lengths.md)

## Sources

- Yufei Zhao, *Lemmas in Euclidean Geometry*, IMO training notes, 2007, Lemma 2 (diameter of the incircle), https://yufeizhao.com/olympiad/geolemmas.pdf.

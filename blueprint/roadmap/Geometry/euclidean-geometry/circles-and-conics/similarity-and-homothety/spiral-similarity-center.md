# Center of a spiral similarity

Identify the Euclidean plane with $\mathbb{C}$. Let $A, B, C, D$ be pairwise distinct points such that the lines $AC$ and $BD$ meet in a single point $X$ distinct from $A, B, C, D$, and suppose that the circles through $A, B, X$ and through $C, D, X$ meet in a point $O \ne X$. Then $O \ne A$, $O \ne B$ and

$$(C - O)(B - O) = (D - O)(A - O),$$

so the spiral similarity $z \mapsto O + \alpha(z - O)$ with $\alpha = (C - O)/(A - O)$ maps $A$ to $C$ and $B$ to $D$: $O$ is the center of the spiral similarity carrying segment $AB$ to segment $CD$. By the same identity, $z \mapsto O + \frac{B - O}{A - O}(z - O)$ maps $A$ to $B$ and $C$ to $D$.

The circles through $A, B, X$ and through $C, D, X$ exist because $X$ lies on neither line $AB$ nor line $CD$. If they are tangent at $X$, then $AB \parallel CD$ and the spiral similarity is the homothety centered at $X$.

Proof sketch: in the two circles, angles in the same segment (as directed angles mod $\pi$, which Mathlib proves) give $\angle OBD = \angle OAC$ and $\angle OCA = \angle ODB$, so the triangles $OAC$ and $OBD$ are directly similar, which is the displayed identity.

## Depends on

None among the pages; the statement uses only complex arithmetic and circles through three points.

## Proof depends on

None among the pages; the proof sketch above uses the inscribed-angle theorem, which Mathlib proves.

## Sources

- Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009 notes, <https://yufeizhao.com/olympiad/cyclic_quad.pdf>, Section 4, Facts 4, 5 and 6.
- Y. Zhao, *Lemmas in Euclidean Geometry*, IMO Training 2007, <https://yufeizhao.com/olympiad/geolemmas.pdf>, Lemma 3 ("Dude, where's my spiral center?").
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 3.3 (definition of spiral similarity).

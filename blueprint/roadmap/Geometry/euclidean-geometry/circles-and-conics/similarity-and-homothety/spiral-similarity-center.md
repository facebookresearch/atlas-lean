# Center of a spiral similarity

Identify the Euclidean plane with $\mathbb{C}$. Let $X, A, B \in \mathbb{C}$ with $\operatorname{Im}\big(\overline{(A - X)}\,(B - X)\big) \ne 0$, that is, $A - X$ and $B - X$ are linearly independent over $\mathbb{R}$, and let $C = X + \alpha (A - X)$ and $D = X + \beta (B - X)$ for real numbers $\alpha, \beta \notin \{0, 1\}$. Then:

1. there are points $U$ and $V$ with $|AU| = |BU| = |XU|$ and $|CV| = |DV| = |XV|$, the centers of circles through $A, B, X$ and through $C, D, X$;
2. for any such $U$ and $V$ and any point $O \ne X$ with $|OU| = |XU|$ and $|OV| = |XV|$, a common point other than $X$ of the two circles, $O$ is distinct from $A$, $B$, $C$ and $D$, one has $(C - O)(B - O) = (D - O)(A - O)$, the spiral similarity $z \mapsto O + \frac{C - O}{A - O}(z - O)$ maps $A$ to $C$ and $B$ to $D$, and $z \mapsto O + \frac{B - O}{A - O}(z - O)$ maps $A$ to $B$ and $C$ to $D$;
3. for any such $U$ and $V$ with $V - X = l\,(U - X)$ for a real number $l$, that is, when the two circles are tangent at $X$, one has $\alpha = \beta$, the homothety $z \mapsto X + \alpha (z - X)$ maps $A$ to $C$ and $B$ to $D$, and $D - C = \alpha (B - A)$.

## Remarks

Zhao (*Cyclic quadrilaterals: the big picture*, Section 4, Fact 5) states the theorem for four distinct points $A, B, C, D$ of the plane such that $AC$ is not parallel to $BD$, with $X$ the intersection point of the lines $AC$ and $BD$ and $O$ the second intersection point of the circumcircles of $ABX$ and $CDX$: then $O$ is the center of the spiral similarity that carries $A$ to $C$ and $B$ to $D$, and, by Fact 6, also the center of the one that carries $A$ to $B$ and $C$ to $D$.

Pairwise distinct points $A, B, C, D$ such that the lines $AC$ and $BD$ meet in a single point $X$ distinct from $A, B, C, D$ are exactly those of the statement: $C$ lies on the line $XA$ and $D$ on the line $XB$, other than $X$, $A$ and $B$, and the two lines are distinct. The circles through $A, B, X$ and through $C, D, X$ exist because $X$ lies on neither line $AB$ nor line $CD$, and the center of each is unique. By item 3, if they are tangent at $X$, then $AB \parallel CD$ and the spiral similarity is the homothety centered at $X$.

## Proof sketch

In the two circles, angles in the same segment (as directed angles mod $\pi$, which Mathlib proves) give $\angle OBD = \angle OAC$ and $\angle OCA = \angle ODB$, so the triangles $OAC$ and $OBD$ are directly similar, which is the identity of item 2.

## Sources

- Y. Zhao, *Cyclic quadrilaterals: the big picture*, Winter Camp 2009 notes, <https://yufeizhao.com/olympiad/cyclic_quad.pdf>, Section 4, Facts 4, 5 and 6.
- Y. Zhao, *Lemmas in Euclidean Geometry*, IMO Training 2007, <https://yufeizhao.com/olympiad/geolemmas.pdf>, Lemma 3 ("Dude, where's my spiral center?").
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 3.3 (definition of spiral similarity).

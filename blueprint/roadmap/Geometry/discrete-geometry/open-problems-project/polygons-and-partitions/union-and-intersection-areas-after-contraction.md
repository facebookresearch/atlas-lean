# Union and intersection areas after contraction

Let $N\geq1$. For each label $i$ choose a radius $r_i\geq0$, and write $D(x,r)$ for the closed planar disk with center $x$ and radius $r$. If the planar configuration $q=(q_i)_{i=1}^N$ is a contraction of $p=(p_i)_{i=1}^N$, then

$$
\operatorname{area}\!\left(\bigcup_{i=1}^N D(q_i,r_i)\right)
\leq \operatorname{area}\!\left(\bigcup_{i=1}^N D(p_i,r_i)\right),
\qquad
\operatorname{area}\!\left(\bigcap_{i=1}^N D(q_i,r_i)\right)
\geq \operatorname{area}\!\left(\bigcap_{i=1}^N D(p_i,r_i)\right).
$$

Pushing centers closer cannot enlarge the union or shrink the common intersection in area. The radii may differ between labels but each disk keeps its own radius. There is no assumption of a continuous contraction in the plane. The first inequality answers The Open Problems Project's question about union area; the second is its companion for intersections.

## Depends on

- [Endpoint contractions of labeled centers](endpoint-contractions-of-labeled-centers.md): the hypothesis compares the two planar configurations.
- [Euclidean volume](../../../not-yet-classified/symmetric-mahler-volume-bound/euclidean-volume.md): area is two-dimensional Lebesgue measure.

## Proof depends on

- [A four-dimensional motion of planar centers](a-four-dimensional-motion-of-planar-centers.md): run the motion backwards to obtain an expansion in four dimensions. The centers at its ends lie in the original plane.

Bezdek and Connelly's Theorem 1 (§3, p. 223) transfers a piecewise-analytic expansion in two extra dimensions to volume inequalities in the original dimension; the motion of their Lemma 1 is analytic in $t$. Applying it to the reversed motion gives both planar inequalities.

## Expansion

Distinguish the higher-dimensional volume-comparison theorem from the explicit path. Its proof uses volume variation in a moving ball configuration; the distance calculation for the path alone does not prove either area inequality.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://doi.org/10.1515/crll.2002.101), J. reine angew. Math. 553 (2002), 221–236, §3, Theorem 1 and Corollary 1. The paper states the corollary for an expansion; exchanging its endpoints gives the inequalities above.
- [The Open Problems Project, problem 18](https://topp.openproblem.net/p18), “Pushing Disks Together.”

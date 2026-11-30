# When a comparison triangle is flat

For a triangle in a geodesic CAT(0) metric space, matching three side lengths fixes a Euclidean model; it does not make the triangle flat. Flatness here means that an isometry from the **filled** model onto the convex hull in the space takes each marked vertex to its counterpart. Assume the three triangle inequalities are strict. Use global CAT(0) comparison: distances between points on the sides cannot exceed the corresponding Euclidean distances. For geodesic metric spaces this is the CAT(0) condition characterised by the quadrilateral inequality (Sato, Theorem 1.1).

At a vertex there are two angles to keep apart. The **model angle** uses the full side lengths. The **Alexandrov angle** measures how two segments leave the vertex: take the limit of the model angles for points at equal arclength tending to zero. Paulin calls this latter angle, not the full-size one, an *angle de comparaison*. Each Alexandrov angle is at most its model angle. Thus a sum of $\pi$ for the three Alexandrov angles forces agreement at every vertex; a sum of $\pi$ for the model angles is automatic.

## Expansion

- Equality of the two angles at one vertex forces every distance from that vertex to the opposite side to match the model, and every pair of points in an ordered subdivision of the side to subtend its model angle there.
- Under that one-vertex equality, matching arclength along all segments from the vertex to the opposite side gives a marked isometry of the solid Euclidean triangle onto the ambient convex hull.
- Such a filling exists if and only if one distance from a vertex to a point strictly inside the opposite side matches the model, equivalently if and only if one chord joining the open interiors of two different sides has model length.

## Depends on

- [CAT(0) metric spaces](is-catzero.md)
- [Distance-realising segments](../geodesics-in-metric-spaces/is-geodesic-segment.md)
- [The finite comparison angle](../../discrete-geometry/part-02/four-point-comparison-for-curvature-bounded-belo/comparison-angle.md), at curvature zero.

## Proof depends on

- [Identification of the zero-curvature model angle with the Euclidean angle](../../discrete-geometry/part-02/euclidean-affine-spaces-are-alexandrov-of-curvat/comparison-angle-zero-eq-angle.md)

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, Definition 3.58, pp. 327–329, and Exercise E.57, p. 336 (angle sum and convex hull).
- S. R. B. Poulsen, [*A gentle introduction to CAT(0) spaces*](https://arxiv.org/pdf/2406.09883v1), v1, Proposition 2.1.7 and Lemma 3.4.5, the latter on printed pp. 20–21 (PDF pp. 21–22): the angular triangle inequality and the one-vertex filling argument.
- S. Alexander, V. Kapovitch and A. Petrunin, [*Alexandrov geometry: foundations*](https://arxiv.org/pdf/1903.08539v6), v6, Exercise 9.20, pp. 117–118, and semisolution, p. 277: tests on the boundary map and a remark on its extension, specialised here to curvature zero.
- T. Sato, [*An alternative proof of Berg and Nikolaev’s characterization of CAT(0)-spaces via quadrilateral inequality*](https://www.math.kyoto-u.ac.jp/preprint/2008/08sato.pdf), Theorem 1.1 and §2, preprint pp. 1–3 (the geodesic-space characterisation).

# From elementary to olympiad geometry

This is a reading path, not an additional theorem or a universal contest syllabus. Follow the canonical articles and the pinned Mathlib source below; elementary facts and general APIs are reused rather than restated as new formalization tasks. Each stage combines a mathematical toolkit with problems that test when to use it.

## 1. Euclidean language and elementary synthetic geometry

Learn incidence, betweenness, parallel and perpendicular lines, congruence, similarity, and the distinction between a segment and its complete line. State noncollinearity before introducing a triangle's circumcircle, and distinguish an angle between rays from a directed angle between lines.

Use Mathlib's [triangle angle sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Triangle.lean#L315 "EuclideanGeometry.angle_add_angle_add_angle_eq_pi"), [cosine rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Triangle.lean#L58 "InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle") and [sine rule](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Triangle.lean#L66 "InnerProductGeometry.sin_angle_mul_norm_eq_sin_angle_mul_norm"). These forms work in greater generality than nondegenerate plane triangles. The cosine rule also gives the Pythagorean identity in the right-angle case.

Continue with the [angle-bisector theorem](triangle-geometry/angle-bisector-theorem/README.md), [intercept theorem](triangle-geometry/intercept-theorem.md), [hinge theorem](triangle-geometry/hinge-theorem/README.md) and [triangle geometry](triangle-geometry/README.md). Practice writing an argument that survives moving a point from a side to its extension; a diagram is not a betweenness hypothesis.

## 2. Core olympiad tools: angles, lengths and circles

Read Evan Chen's [*How to Use Directed Angles*](https://web.evanchen.cc/handouts/Directed-Angles/Directed-Angles.pdf). Directed line angles are taken modulo $180^\circ$; Mathlib's oriented vector angles live in `Real.Angle`, modulo $2\pi$. Mathlib expresses equality modulo $\pi$ as equality of doubled oriented angles: see [equal directed angles on a circle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L260 "EuclideanGeometry.Cospherical.two_zsmul_oangle_eq") and the [converse with a concyclic-or-collinear conclusion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Sphere.lean#L611 "EuclideanGeometry.concyclic_or_collinear_of_two_zsmul_oangle_eq"). Check the distinctness and noncollinearity hypotheses before applying a cyclicity criterion. Mathlib also supplies [oriented-angle addition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Basic.lean#L451 "Orientation.oangle_add") for nonzero vectors.

Combine the [circle and conic configurations](circles-and-conics/README.md) with [power of a point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L224 "EuclideanGeometry.Sphere.power"), its [secant-distance product theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Power.lean#L255 "EuclideanGeometry.Sphere.mul_dist_eq_abs_power"), and [Ptolemy's theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Ptolemy.lean#L57 "EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical"). The secant theorem gives the absolute value of the power when using unsigned distances. Ptolemy's linked formulation uses an intersection point lying strictly between each opposite pair of vertices; concyclicity alone does not specify their cyclic order.

For cevian and collinearity problems, pair [Ceva's product-of-distances theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Affine/Ceva.lean#L32 "Affine.Triangle.prod_dist_eq_prod_dist_of_mem_line_of_mem_line") with [Menelaus](triangle-geometry/menelaus-s-theorem/README.md). The cited Ceva result gives the product identity from concurrency; do not infer its converse without the relevant sign and incidence conditions.

## 3. Configurations and transformations

Study the circumcenter, orthocenter, incenter and excenters, then the Euler line and nine-point circle. Mathlib's [orthocenter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/MongePoint.lean#L365 "Affine.Triangle.orthocenter") is developed through the Monge point, and [the altitude feet lie on the nine-point circle](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/NinePointCircle.lean#L232 "Affine.Triangle.altitudeFoot_mem_ninePointCircle"). Continue with [Euler's circumcenter–incenter relation](triangle-geometry/euler-oi.md), [Feuerbach](triangle-geometry/feuerbach-theorem.md), [Miquel](circles-and-conics/miquel-theorem.md), and the configurations in the triangle and circle guides.

Use reflections, homotheties and spiral similarities to reveal a correspondence between two figures before introducing coordinates. For inversion, reuse [Mathlib's inversion map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L45 "EuclideanGeometry.inversion") and its circle/hyperplane results. Classical inversion excludes its center and uses a positive radius; the Lean map is total, so applications must state the geometric restrictions explicitly.

Yufei Zhao's [*Lemmas in Euclidean Geometry*](https://yufeizhao.com/olympiad/geolemmas.pdf) provides a problem-based route through symmedians, incircle diameters, spiral-similarity centers, arc midpoints, and curvilinear incircles. Check the exceptional configurations before using a tangent intersection or a second circle intersection.

## 4. Advanced olympiad methods

Choose a representation for the configuration rather than for the name of the problem:

- **Barycentric coordinates:** begin with [affine-basis coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Basis.lean#L178 "AffineBasis.coord"). Normalized affine coordinates sum to one; homogeneous barycentric triples are defined only up to a nonzero scale, and a zero coordinate sum describes a projective point at infinity rather than an ordinary affine point. Use Chen's barycentric handout through the [geometry articles index](https://web.evanchen.cc/olympiad.html) for the olympiad method.
- **Complex coordinates:** use the unit circle when conjugation turns circle membership into an algebraic relation. Prove the coordinate identification and nonzero denominators before clearing fractions; complex arithmetic is a representation, not a substitute for the geometric hypotheses.
- **Trigonometric and metric methods:** combine sine/cosine rules, areas and ratios with [Routh](triangle-geometry/routh.md), [Brahmagupta](polygons/brahmagupta-area.md) and [Erdős–Mordell](triangle-geometry/erd-s-mordell-inequality/README.md). Separate strict inequalities from equality cases and distinguish distances to lines from distances to segments.
- **Projective tools:** harmonic division, poles and polars, and [Pascal and Pappus](circles-and-conics/pascal-s-and-pappus-s-hexagon-theorems/README.md) explain incidence patterns beyond angle chasing. Do not import affine lengths or angles through an arbitrary projective map.
- **Extremal and locus arguments:** prove the existence and location of an extremizer and account for endpoints, excluded points and limiting configurations. A picture of a smallest triangle is not an existence proof.

Chen's [OTIS geometry catalog](https://catalog.evanchen.cc/G/) separates elementary geometry, classical configurations, inversion, spiral similarity, barycentrics, complex numbers, harmonic/projective methods, porisms and mixed geometric inequalities. Its “Inversion and Spiral”, “Super Bary” and “Super Complex” units give focused follow-ups, and “G6 Summit” combines methods in capstone problems.

## 5. Synthesis and problem practice

Use the related problems in Zhao's handout as capstones: the symmedian section includes the 2003 IMO shortlist tangent/bisector configuration; the spiral-similarity section includes the 2005 IMO moving-quadrilateral configuration; and the arc-midpoint section includes the 2006 IMO incenter inequality. The handout is an exercise source.

For each problem, record the exact configuration, construct or justify every named point, separate existence from uniqueness, and list the canonical results used. Test an equilateral, isosceles, right-angle and limiting configuration when each is compatible with the hypotheses. These checks help detect a wrong statement; they do not replace proof. Reuse a general theorem when it already implies the problem rather than create a parallel formalization target.

The [polygons](polygons/README.md), [solid and spherical geometry](solid-and-spherical/README.md), [isometries and symmetry](isometries-and-symmetry/README.md), and [foundations and constructions](foundations-and-constructions/README.md) guides extend this path to spatial problems, transformations and exact constructibility. The [Gauss–Wantzel theorem](../../FieldTheory/galois-theory/gauss-wantzel-theorem-on-constructible-polygons/gauss-wantzel-constructible-polygon.md) remains in its field-theory home.

## Sources

- Evan Chen, [*Olympiad Articles*](https://web.evanchen.cc/olympiad.html), Geometry section, and [OTIS Unit Wiki: Geometry](https://catalog.evanchen.cc/G/), public reading guides.
- Yufei Zhao, [*Lemmas in Euclidean Geometry*](https://yufeizhao.com/olympiad/geolemmas.pdf), IMO Training 2007, updated July 20, 2007, especially §§1–6 and their related problems.
- Mathlib source at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with declaration-specific links above.

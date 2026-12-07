# Volume of a simplex as a determinant

Let $n \ge 1$ and let $p_0, p_1, \dots, p_n \in \mathbb{R}^n$ be any $n + 1$ points. Write $\operatorname{vol}$ for Lebesgue measure on $\mathbb{R}^n$ and $\operatorname{conv}\{p_0, \dots, p_n\}$ for the convex hull. Then

$$
\operatorname{vol}\bigl(\operatorname{conv}\{p_0, \dots, p_n\}\bigr) = \frac{1}{n!}\,\bigl|\det\bigl[\,p_1 - p_0 \;\; p_2 - p_0 \;\; \cdots \;\; p_n - p_0\,\bigr]\bigr|,
$$

where the matrix has the column vectors $p_i - p_0$. Both sides vanish exactly when the points are affinely dependent, so the formula needs no nondegeneracy hypothesis. For $n = 2$ this is the [determinant formula for the area of a triangle](../../../../MeasureTheory/lebesgue-measure/volumes-of-polytopes/triangle/to-real-volume-convex-hull-triangle.md).

The convex hull is the image of the standard simplex $\{x \in \mathbb{R}^n : x_i \ge 0,\ \sum_i x_i \le 1\}$ under the affine map $x \mapsto p_0 + \sum_i x_i (p_i - p_0)$; Lebesgue measure scales by the absolute value of the determinant of the linear part ([MeasureTheory.Measure.addHaar_image_linearMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L297 "MeasureTheory.Measure.addHaar_image_linearMap")), and the standard simplex has volume $1/n!$, since the cross-polytope $\{x : \sum_i \lvert x_i \rvert \le 1\}$ of volume $2^n/n!$ is the union of its $2^n$ reflected copies, one in each orthant, meeting in null sets.

## Expansion

Statement prerequisites:

None. The statement uses only Lebesgue measure, convex hulls and determinants on $\mathbb{R}^n$.

Proof prerequisites:

- [Volume of the cross-polytope](../../../../MeasureTheory/lebesgue-measure/volumes-of-polytopes/cross-polytope/volume-coordinate-cross-polytope.md): the volume $1/n!$ of the standard simplex.

## Sources

- Wikipedia, *Simplex*, revision 1386848390 (21 November 2026), section "Volume": the volume of an $n$-simplex with vertices $v_0, \dots, v_n$ is $\frac{1}{n!}\lvert\det(v_1 - v_0, \dots, v_n - v_0)\rvert$, and the standard ordered simplex has volume $1/n!$.
- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, §41.6, proof of Theorem 34.5: $\det A = (-1)^d\, d!\,\operatorname{vol}(\Delta)$ for the matrix $A$ of homogeneous vertex coordinates.

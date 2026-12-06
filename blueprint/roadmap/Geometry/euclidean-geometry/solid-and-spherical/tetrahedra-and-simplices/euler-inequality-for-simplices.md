# Euler's inequality for simplices

Let $n \ge 1$ and let $p_0, \dots, p_n \in \mathbb{R}^n$ be affinely independent, the vertices of an $n$-simplex $\Delta$. Let $R$ be its circumradius, the radius of the sphere through the vertices, and $r$ its inradius, the radius of the largest closed ball contained in $\Delta$ (equivalently, of the sphere inside $\Delta$ tangent to the hyperplanes of all $n + 1$ facets). Then

$$
R \ge n\, r ,
$$

and equality holds when $\Delta$ is regular, that is, when all its edges have the same length. For $n = 2$ this is Euler's inequality $R \ge 2r$ for triangles, and for $n = 3$ it is $R \ge 3r$ for tetrahedra; for $n = 1$ both sides equal half the length of the segment.

For a point $Q$ let $\delta_i(Q)$ be its signed distance to the hyperplane of the $i$-th facet, positive on the side of $\Delta$, and let $S_i$ be the $(n-1)$-dimensional volume of that facet; decomposing $\Delta$ into the cones from $Q$ over its facets gives $\sum_i S_i\, \delta_i(Q) = n \operatorname{vol}(\Delta)$, so a ball of radius $\rho$ meeting every facet hyperplane has $\rho \ge n \operatorname{vol}(\Delta) / \sum_i S_i = r$ ([Affine.Simplex.inradius_eq_abs_inv_sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Incenter/Basic.lean#L507 "Affine.Simplex.inradius_eq_abs_inv_sum") with [Affine.Simplex.volume_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Basic.lean#L40 "Affine.Simplex.volume_eq")). The homothety with centre the centroid and ratio $-1/n$ maps each vertex to the centroid of the opposite facet ([Affine.Simplex.point_vsub_centroid_eq_smul_vsub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Simplex/Centroid.lean#L346 "Affine.Simplex.point_vsub_centroid_eq_smul_vsub")), so it maps the circumsphere to a sphere of radius $R/n$ through points of every facet, and $R/n \ge r$.

## Expansion

Statement prerequisites:

None. The circumradius and the inradius are defined in the statement.

Proof prerequisites:

None. The argument above uses only the Mathlib facts it links.

## Sources

- Y.-D. Wu and Z.-H. Zhang, *On the circumradius of a special class of n-simplices*, arXiv:1007.1602v2, 2010, <https://arxiv.org/abs/1007.1602v2>, inequality (1.1): "For the circumradius $R$ and the inradius $r$, we have the celebrated Euler's inequality $R \ge nr$", for a non-degenerate $n$-simplex in Euclidean $n$-space.
- S. Yang and S. Cheng, *Inequalities for inscribed simplex and applications*, J. Inequal. Pure Appl. Math. 7(5) (2006), Art. 165, <https://www.maths.tcd.ie/EMIS/journals/JIPAM/images/019_05_JIPAM/019_05.pdf>, inequality (1.3) and Corollary 1.2, with equality for the regular simplex; they credit the inequality to M. S. Klamkin, *Inequality for a simplex*, SIAM Rev. 27(4) (1985), 576.

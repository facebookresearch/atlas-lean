# Linear blend skinning and the collapse of blended rotations

Skeletal skinning deforms a mesh surface from the rigid motions of an underlying skeleton. Linear blend skinning averages the influencing joint matrices linearly; because $\mathrm{SO}(3)$ is not closed under convex combinations, the blended transformation is generally not rigid, producing volume loss and the "candy-wrapper" collapse.

**Definition (linear blend skinning).** Let joints $j \in \{1, \dots, p\}$ have rigid transformations $C_j \in \mathrm{SE}(3)$ mapping the rest pose to the animated pose in homogeneous coordinates. A rest-pose vertex $v$ influenced by joints $j_1, \dots, j_n$ with weights $w_1, \dots, w_n$—normally convex ($w_i \ge 0$ and $\sum_{i=1}^n w_i = 1$)—deforms to

$$
v' = \sum_{i=1}^{n} w_i\, C_{j_i} v = \Big(\sum_{i=1}^{n} w_i\, C_{j_i}\Big) v .
$$

**Non-rigidity and two-joint collapse.** With $\sum_i w_i = 1$, the blended $4 \times 4$ matrix $M = \sum_i w_i C_{j_i}$ has last row $(0, 0, 0, 1)$, so $M$ is an affine transformation, but its $3 \times 3$ linear part $\sum_i w_i R_{j_i}$ need not lie in $\mathrm{SO}(3)$. In the two-joint twist example with $C_{j_1} = I$, $C_{j_2}$ the rotation by $\pi$ ($180^\circ$) about the $x$-axis, and weights $w_1 = w_2 = 1/2$, the linear part is $\mathrm{diag}(1, 0, 0)$: every point $(x, y, z)$ maps to $(x, 0, 0)$, collapsing a cross-section orthogonal to the bone axis to a single point on that axis.

**Boundary.** Vertex weights, rest-pose binding, and joint selection are modeling inputs; this definition makes no claim about visual quality or mesh rendering.

## Depends on

- [Homogeneous transformation matrices represent rigid motions](../../../../Physics/classical-mechanics/robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Proof depends on

None.

## Expansion

The following general two-joint formula is derived directly from the definition. Suppose two joints share a rotation axis through the origin and rotate by angles $0$ and $\varphi$ with weights $w_1 = w_2 = 1/2$. On the plane orthogonal to the axis, the $2 \times 2$ linear part is

$$
\tfrac{1}{2}\big(I + \mathrm{Rot}(\varphi)\big) = \cos(\varphi/2)\,\mathrm{Rot}(\varphi/2),
$$

which follows from the half-angle identities $1 + \cos\varphi = 2\cos^2(\varphi/2)$ and $\sin\varphi = 2\sin(\varphi/2)\cos(\varphi/2)$. Thus linear blend skinning turns the cross-section by $\varphi/2$ while scaling its lengths by $|\cos(\varphi/2)|$ and its area by $\cos^2(\varphi/2)$; at $\varphi = \pi$ the scale factor vanishes, giving $\mathrm{diag}(1, 0, 0)$.

## Sources

- L. Kavan, *Real-time Skeletal Animation*, Doctoral Thesis, Czech Technical University in Prague, 2007: Section 2.1 (p. 14, origin credited to Magnenat-Thalmann et al. 1988); Section 2.2.1 (pp. 18–20, convex weights, Equation (2.6) for linear blend skinning, and Figure 2.5 showing the $180^\circ$ twist candy-wrapper artifact); Chapter 3 (p. 32, non-rigidity of linear blends of rigid transformations, Figure 3.1).
- L. Kavan, S. Collins, J. Žára and C. O'Sullivan, "Geometric skinning with approximate dual quaternion blending", *ACM Transactions on Graphics* 27(4), Article 105, 2008, [doi:10.1145/1409625.1409627](https://doi.org/10.1145/1409625.1409627): Section 2.1 (historical credit to Magnenat-Thalmann et al. 1988); Section 2.2, Equation (1) (linear blend skinning and convex weights) and Figure 4 (two-joint $180^\circ$ $x$-axis twist collapsing a vertex at $w_1 = w_2 = 1/2$ onto the axis).
- N. Magnenat-Thalmann, R. Laperrière and D. Thalmann, "Joint-dependent local deformations for hand animation and object grasping", *Proceedings of Graphics Interface '88*, pp. 26–33, 1988, [doi:10.20380/GI1988.04](https://doi.org/10.20380/GI1988.04): cited as the historical origin of skeleton-driven skin deformation per Kavan (2007, Section 2.1; 2008, Section 2.1).

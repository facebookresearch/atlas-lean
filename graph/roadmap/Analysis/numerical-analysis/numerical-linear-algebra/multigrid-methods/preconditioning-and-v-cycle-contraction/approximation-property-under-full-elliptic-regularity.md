# Regularity-and-approximation property for finite element hierarchies under full elliptic regularity

For conforming Lagrange finite element discretizations, on nested shape-regular and quasi-uniform meshes, of a symmetric elliptic problem with full regularity, assume $d\le3$, uniformly bounded $H/h$ and $V_h\ne\{0\}$. Then the energy projection from a fine space onto a nested coarse space satisfies the approximation property used for the contraction of the symmetric V-cycle.

Let $\Omega \subset \mathbb{R}^d$ be a bounded polyhedral domain with $d \le 3$, so that $H^2(\Omega)$ embeds in the continuous functions and nodal interpolation applies to $H^2$ functions. Let $a(\cdot, \cdot)$ be a symmetric, bounded and coercive bilinear form on $H^1_0(\Omega)$, with energy norm $\|v\|_A^2 = a(v, v)$, and assume full elliptic regularity: for every $f \in L^2(\Omega)$, the solution $u \in H^1_0(\Omega)$ of $a(u, v) = (f, v)_{L^2}$ for all $v \in H^1_0(\Omega)$ lies in $H^2(\Omega)$ with $\|u\|_{H^2} \le C_R \|f\|_{L^2}$. Let $\mathcal{T}_H$ and $\mathcal{T}_h$ be conforming simplicial triangulations of $\Omega$ from one shape-regular family, of mesh sizes $H$ and $h$, with $\mathcal{T}_h$ a refinement of $\mathcal{T}_H$ and quasi-uniform (every element of $\mathcal{T}_h$ has diameter at least $c h$ for a fixed $c > 0$), and let $V_H \subset V_h \subset H^1_0(\Omega)$ be the Lagrange finite element spaces of one degree $r \ge 1$ on them. Let $A_h : V_h \to V_h$ be the discrete operator, $(A_h v, w)_{L^2} = a(v, w)$ for $v, w \in V_h$, with largest eigenvalue $\rho_{A_h}$ ($V_h \ne \{0\}$), and $P_H : V_h \to V_H$ the projection orthogonal for $a(\cdot, \cdot)$. If $H / h$ is bounded, there is a constant $C$ independent of $h$ and $H$ (depending on $\Omega$, $d$, $r$, the shape-regularity and quasi-uniformity constants, the bound on $H/h$, the continuity and coercivity constants of $a$ and $C_R$) such that

$$
\|v_h - P_H v_h\|_A \le C H \, \|A_h v_h\|_{L^2} \qquad \text{for all } v_h \in V_h .
$$

Together with the inverse inequality on the quasi-uniform mesh $\mathcal{T}_h$, which bounds $\rho_{A_h}$ by a constant times $h^{-2}$, this gives the approximation property $\|v_h - P_H v_h\|_A^2 \le c_a \rho_{A_h}^{-1} \|A_h v_h\|_{L^2}^2$ with $c_a$ independent of the mesh.

## Expansion

A complete page needs: (1) the setting above made precise, with the dependence of every constant; (2) for the solution $u$ of the continuous problem with right-hand side $A_h v_h$, the regularity bound $\|u\|_{H^2} \le C_R \|A_h v_h\|_{L^2}$ and the energy error estimates $\|u - v_h\|_A \le C h \|u\|_{H^2}$ and $\|u - P_H v_h\|_A \le C H \|u\|_{H^2}$ from Céa's lemma and nodal interpolation ($s = 2 > d/2$ needs $d \le 3$), using that $v_h$ and $P_H v_h$ are the Galerkin approximations of $u$ in $V_h$ and, by nestedness, in $V_H$; (3) the triangle inequality, giving the estimate above; and (4) the bound $\rho_{A_h} \le C h^{-2}$ from the global inverse inequality on the quasi-uniform mesh, which converts $H^2$ into a multiple of $\rho_{A_h}^{-1}$.

## Depends on

None.

## Proof depends on

- [Higher-dimensional H¹ and L² a priori error estimates for conforming Lagrange FEM](../../../discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/lagrange-fem-h1-and-l2-error-estimates.md)
- [Inverse inequalities on shape-regular finite-element meshes](../../../discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md)

## Related topics

- [Level-independent energy contraction of the symmetric V-cycle](symmetric-v-cycle-energy-contraction.md): the theorem that uses this approximation property.

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §4.1 (full regularity, approximation property (23) and its proof through the continuous problem with right-hand side $A_h u_h$, with the bound $H/h \le C$), pp. 11–12, and §3.1 (the inverse inequality with $\rho_A = C h^{-2}$ in the finite element setting), p. 7; §1.3, Remark 1.3, on replacing the scaling $h^\alpha$ by the inverse of $\rho(A)$, p. 4. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6 (not read; unverified).

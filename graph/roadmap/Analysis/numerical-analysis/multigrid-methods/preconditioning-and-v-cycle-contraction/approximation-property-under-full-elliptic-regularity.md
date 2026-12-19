# Regularity-and-approximation property for finite element hierarchies under full elliptic regularity

For finite element discretizations of an elliptic problem with full regularity, the energy projection from a fine space onto a nested coarse space satisfies the approximation property used for the contraction of the symmetric V-cycle.

Let $V_H \subset V_h$ be nested finite element spaces, of mesh sizes $H$ and $h$, for a second-order elliptic problem whose solutions satisfy the full regularity estimate $\|u\|_{H^2} \le C_R \|f\|_{L^2}$. Let $a(\cdot, \cdot)$ be its bilinear form, $\|\cdot\|_A$ the energy norm $\|v\|_A^2 = a(v, v)$, $A_h : V_h \to V_h$ the discrete operator, $(A_h v, w)_{L^2} = a(v, w)$ for $v, w \in V_h$, with largest eigenvalue $\rho_{A_h}$, and $P_H : V_h \to V_H$ the projection orthogonal for $a(\cdot, \cdot)$. If $H / h$ is bounded, there is a constant $C$ independent of $h$ and $H$ such that

$$
\|v_h - P_H v_h\|_A \le C H \, \|A_h v_h\|_{L^2} \qquad \text{for all } v_h \in V_h .
$$

Together with the inverse inequality, which bounds $\rho_{A_h}$ by a constant times $h^{-2}$, this gives the approximation property $\|v_h - P_H v_h\|_A^2 \le c_a \rho_{A_h}^{-1} \|A_h v_h\|_{L^2}^2$ with $c_a$ independent of the mesh.

## Expansion

A complete page needs: (1) a precise finite element setting (domain, form, element family, nested quasi-uniform meshes with bounded ratio $H/h$) in which full $H^2$ regularity holds; (2) for the solution $u$ of the continuous problem with right-hand side $A_h v_h$, the regularity bound $\|u\|_{H^2} \le C_R \|A_h v_h\|_{L^2}$ and the energy error estimates $\|u - v_h\|_A \le C h \|u\|_{H^2}$ and $\|u - P_H v_h\|_A \le C H \|u\|_{H^2}$, using that $v_h$ and $P_H v_h$ are the Galerkin approximations of $u$ in $V_h$ and, by nestedness, in $V_H$; (3) the triangle inequality, giving the estimate above; and (4) the bound $\rho_{A_h} \le C h^{-2}$ from the inverse inequality, which converts $H^2$ into a multiple of $\rho_{A_h}^{-1}$.

## Depends on

None.

## Proof depends on

- [Higher-dimensional H¹ and L² a priori error estimates for conforming Lagrange FEM](../../higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/lagrange-fem-h1-and-l2-error-estimates.md)
- [Inverse inequalities on shape-regular finite-element meshes](../../higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md)

## Related topics

- [Level-independent energy contraction of the symmetric V-cycle](symmetric-v-cycle-energy-contraction.md): the theorem that uses this approximation property.

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §4.1 (full regularity, approximation property (23) and its proof through the continuous problem with right-hand side $A_h u_h$, with the bound $H/h \le C$), pp. 11–12, and §3.1 (the inverse inequality with $\rho_A = C h^{-2}$ in the finite element setting), p. 7; §1.3, Remark 1.3, on replacing the scaling $h^\alpha$ by the inverse of $\rho(A)$, p. 4. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 6 (not read; unverified).

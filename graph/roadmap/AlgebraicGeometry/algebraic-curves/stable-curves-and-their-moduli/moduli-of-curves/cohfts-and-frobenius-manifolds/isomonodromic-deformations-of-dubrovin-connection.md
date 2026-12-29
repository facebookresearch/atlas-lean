# Isomonodromic deformations and Stokes matrices of Dubrovin's connection

In canonical coordinates $(u_1, \dots, u_N)$ on a semisimple Frobenius manifold, the flatness of Dubrovin's deformed connection is equivalent to the Schlesinger-type isomonodromic deformation equations preserving the Stokes matrix and monodromy data of the irregular linear ODE $\frac{dY}{dz} = (U + \frac{V(u)}{z}) Y$.

Let $\Psi = (\Psi_{i\alpha})$ be the transition matrix from flat coordinates to normalized canonical frames $\tilde{e}_i = \eta_{ii}^{-1/2} \partial_{u_i}$ (so $\Psi^T \Psi = \eta$), set $U := \operatorname{diag}(u_1, \dots, u_N)$, and define the skew-symmetric matrix $V(u) := \Psi \mu \Psi^{-1} = [\Gamma, U]$ where $\Gamma = (\gamma_{ij})$ is the matrix of rotation coefficients (with $\gamma_{ii} = 0$).

**Theorem (Dubrovin 1996, 1999).** In normalized canonical frames, Dubrovin's deformed flat connection $\widetilde{\nabla}$ becomes the meromorphic linear system

$$\frac{\partial Y}{\partial z} = \left( U + \frac{V(u)}{z} \right) Y, \qquad \frac{\partial Y}{\partial u_i} = \left( z E_i + V_i(u) \right) Y,$$

where $E_i$ is the $i$-th elementary diagonal matrix and $V_i = [\Gamma, E_i]$, i.e., $(V_i)_{jk} = \gamma_{jk}(\delta_{ik} - \delta_{ij})$. Then:

1. compatibility ($[\partial_z - U - V/z, \partial_{u_i} - z E_i - V_i] = 0$) is equivalent to the Darboux–Egoroff / WDVV equations, and shows that $V(u)$ solves the **isomonodromic deformation equations** $\partial_{u_i} V = [V_i, V]$;
2. the **monodromy data** of the $z$-equation — the Stokes matrix $S$ at the irregular singularity $z = \infty$ (upper triangular with $1$'s on the diagonal), the central connection matrix $C$, and the monodromy matrix $M_0 = S^{-1} S^T$ at $z = 0$ — are locally independent of the canonical coordinates $(u_1, \dots, u_N)$;
3. conversely, via the Riemann–Hilbert problem, generic monodromy data $(S, \mu, C)$ locally reconstruct a unique semisimple Frobenius manifold, with analytic continuation governed by the braid-group action on Stokes matrices.

## Depends on

- [Dubrovin's deformed flat connection on $TM \times \mathbb{C}^*$](dubrovin-deformed-flat-connection.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)

## Proof depends on

- [Dubrovin's deformed flat connection on $TM \times \mathbb{C}^*$](dubrovin-deformed-flat-connection.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Compatibility of the linear system in canonical frames and the Darboux–Egoroff equations](canonical-frame-system-and-darboux-egoroff-equations.md)
- [Constant Stokes and connection matrices of the linear system in canonical frames](isomonodromy-of-the-canonical-frame-system.md)

## Expansion

The linked pages prove the equivalence in item 1 for the system in canonical frames, and that the Stokes matrices, the monodromy at $z = 0$ and the connection matrices of canonical solutions are constant. A further expansion adds:

- the transformation of Dubrovin's deformed connection to normalized canonical frames, with $V = \Psi \mu \Psi^{-1}$;
- the existence of canonical solutions in sectors, with asymptotics that are uniform in $u$, the triangular form of the Stokes matrix $S$ for an ordering given by an admissible direction, and the relation $M_0 = S^{-1} S^T$;
- the normalization of the solution at $z = 0$ that defines the central connection matrix $C$, also for resonant $\mu$;
- a precise form of item 3: which $(S, \mu, C)$ are admissible, which data fix the flat unit, and up to which equivalence the Frobenius manifold is unique. Some equivalence is needed, since the multiplication of the metric by a nonzero constant changes neither $\Gamma$ nor the linear system;
- the action of the braid group on Stokes matrices for the analytic continuation (Dubrovin 1999, §4–§5).

## Sources

- B. Dubrovin, *Geometry of 2D topological field theories*, Lecture Notes in Mathematics 1620, Springer, 1996, Lecture 4, pp. 214–253, [https://doi.org/10.1007/BFb0094793](https://doi.org/10.1007/BFb0094793).
- B. Dubrovin, *Painlevé transcendents in two-dimensional topological field theory*, in *The Painlevé Property*, Springer, 1999, §4–§5, pp. 324–370, [https://doi.org/10.1007/978-1-4612-1532-5_6](https://doi.org/10.1007/978-1-4612-1532-5_6).
- M. Jimbo, T. Miwa, and K. Ueno, *Monodromy preserving deformation of linear ordinary differential equations with rational coefficients I*, Phys. D 2 (1981), §2–§3, pp. 306–352, [https://doi.org/10.1016/0167-2789(81)90013-0](https://doi.org/10.1016/0167-2789(81)90013-0).

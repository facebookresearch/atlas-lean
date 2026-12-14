# Griffiths residue calculus for smooth projective hypersurfaces

For a smooth hypersurface $X = \{F = 0\} \subset \mathbb{CP}^{n+1}$ of degree $d \ge 1$, the Poincaré residue identifies the primitive Hodge group $H^{n-q, q}_{\mathrm{prim}}(X)$ with the graded component $(R_F)_{(q+1)d - n - 2}$ of the Jacobian ring $R_F = \mathbb{C}[x_0, \dots, x_{n+1}]/J_F$, and translates the infinitesimal variation of Hodge structure into polynomial multiplication.

Let $n \ge 1$, $d \ge 1$, and let $X = \{F = 0\} \subset \mathbb{CP}^{n+1}$ be a smooth complex projective hypersurface defined by a homogeneous polynomial $F \in S_d = \mathbb{C}[x_0, \dots, x_{n+1}]_d$. Let $J_F = (\partial F / \partial x_0, \dots, \partial F / \partial x_{n+1}) \subset S$ be the Jacobian ideal of $F$, and let $R_F = S / J_F = \bigoplus_{m \ge 0} (R_F)_m$ be the **Jacobian ring** (which vanishes for $d = 1$, and for $d \ge 2$ is an Artinian Gorenstein graded algebra with socle in degree $(n + 2)(d - 2)$). Let $\Omega = \sum_{j=0}^{n+1} (-1)^j x_j\, dx_0 \wedge \cdots \wedge \widehat{dx_j} \wedge \cdots \wedge dx_{n+1}$.

**Theorem (Griffiths 1969, Theorem 8.3; Carlson–Griffiths 1980).**

1. **Residue isomorphism.** For every $0 \le q \le n$, sending a homogeneous polynomial $A \in S_{(q+1)d - n - 2}$ to the Poincaré residue of the rational $(n+1)$-form $A\,\Omega / F^{q+1}$ on $\mathbb{CP}^{n+1} \setminus X$ induces a canonical isomorphism

$$\lambda_q : (R_F)_{(q+1)d - n - 2} \xrightarrow{\;\sim\;} H^{n-q, q}_{\mathrm{prim}}(X),$$

with $(R_F)_m = 0$ whenever $m < 0$.
2. **Infinitesimal variation of Hodge structure (IVHS).** For the universal family of smooth degree-$d$ hypersurfaces over $U_d \subset \mathbb{P}(S_d)$, the tangent space at $X$ is $T_{[F]} U_d \cong S_d / \mathbb{C} F$, and for every $0 \le q \le n - 1$ the diagram below commutes (up to a nonzero scalar constant depending only on $q$):

$$\begin{array}{ccc} (R_F)_d \otimes (R_F)_{(q+1)d - n - 2} & \xrightarrow{\;\text{mult}\;} & (R_F)_{(q+2)d - n - 2} \\ \downarrow & & \downarrow\,\lambda_{q+1} \\ H^1(X, T_X) \otimes H^{n-q, q}_{\mathrm{prim}}(X) & \xrightarrow{\;\bar\nabla\;} & H^{n-q-1, q+1}_{\mathrm{prim}}(X) \end{array}$$

In particular, for a smooth surface $S = \{F = 0\} \subset \mathbb{CP}^3$ ($n = 2$), $H^{2,0}(S) \cong (R_F)_{d-4}$, $H^{1,1}_{\mathrm{prim}}(S) \cong (R_F)_{2d-4}$, and $H^{0,2}(S) \cong (R_F)_{3d-4}$.

## Depends on

- [Griffiths transversality for geometric variations of Hodge structure](../variations-of-hodge-structure/griffiths-transversality-for-geometric-vhs.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Logarithmic de Rham complex and Poincaré residue](../mixed-hodge-structures-and-degenerations/logarithmic-de-rham-complex-and-residue.md)

## Proof depends on

- [Griffiths transversality for geometric variations of Hodge structure](../variations-of-hodge-structure/griffiths-transversality-for-geometric-vhs.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Logarithmic de Rham complex and Poincaré residue](../mixed-hodge-structures-and-degenerations/logarithmic-de-rham-complex-and-residue.md)

## Sources

- P. A. Griffiths, *On the periods of certain rational integrals: I*, [Ann. of Math. 90 (1969), 460–495](https://doi.org/10.2307/1970746), §8, Theorem 8.3.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §6.1–§6.2, Theorem 6.5 and Theorem 6.17.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §6.1–§6.2, Theorem 6.1.1 and Theorem 6.2.4.

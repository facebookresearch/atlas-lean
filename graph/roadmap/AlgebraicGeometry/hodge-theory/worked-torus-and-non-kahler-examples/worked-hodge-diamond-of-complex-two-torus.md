# Explicit Hodge diamond and intersection lattice of a complex 2-torus

For any complex $2$-torus $T = \mathbb{C}^2 / \Lambda$, the Hodge numbers are $h^{0,0} = h^{2,2} = 1$, $h^{1,0} = h^{0,1} = h^{2,1} = h^{1,2} = 2$, $h^{2,0} = h^{0,2} = 1$, and $h^{1,1} = 4$, giving Betti numbers $(1, 4, 6, 4, 1)$, Euler characteristic $0$, and intersection lattice $H^2(T, \mathbb{Z}) \cong U^{\oplus 3}$ of signature $(3,3)$.

Let $T = \mathbb{C}^2 / \Lambda$ be a complex $2$-torus with global holomorphic coordinate differentials $dz_1, dz_2$ and antiholomorphic differentials $d\bar z_1, d\bar z_2$. Specializing the constant-coefficient harmonic basis to $n = 2$ gives explicit bases for every $H^{p,q}(T)$:

- Degree $0$: $H^{0,0}(T) = \mathbb{C} \cdot 1$ ($h^{0,0} = 1$, $b_0 = 1$).
- Degree $1$: $H^{1,0}(T) = \operatorname{span}\{dz_1, dz_2\}$ ($h^{1,0} = 2$), $H^{0,1}(T) = \operatorname{span}\{d\bar z_1, d\bar z_2\}$ ($h^{0,1} = 2$, $b_1 = 4$).
- Degree $2$: $H^{2,0}(T) = \mathbb{C} \cdot (dz_1 \wedge dz_2)$ ($h^{2,0} = 1$), $H^{1,1}(T) = \operatorname{span}\{dz_1 \wedge d\bar z_1,\, dz_1 \wedge d\bar z_2,\, dz_2 \wedge d\bar z_1,\, dz_2 \wedge d\bar z_2\}$ ($h^{1,1} = 4$), $H^{0,2}(T) = \mathbb{C} \cdot (d\bar z_1 \wedge d\bar z_2)$ ($h^{0,2} = 1$, $b_2 = 1 + 4 + 1 = 6$).
- Degree $3$: $H^{2,1}(T) = \operatorname{span}\{dz_1 \wedge dz_2 \wedge d\bar z_1,\, dz_1 \wedge dz_2 \wedge d\bar z_2\}$ ($h^{2,1} = 2$), $H^{1,2}(T) = \operatorname{span}\{dz_1 \wedge d\bar z_1 \wedge d\bar z_2,\, dz_2 \wedge d\bar z_1 \wedge d\bar z_2\}$ ($h^{1,2} = 2$, $b_3 = 4$).
- Degree $4$: $H^{2,2}(T) = \mathbb{C} \cdot (dz_1 \wedge dz_2 \wedge d\bar z_1 \wedge d\bar z_2)$ ($h^{2,2} = 1$, $b_4 = 1$).

Thus the Hodge diamond of $T$ is

$$\begin{array}{ccccc} & & 1 & & \\ & 2 & & 2 & \\ 1 & & 4 & & 1 \\ & 2 & & 2 & \\ & & 1 & & \end{array}$$

with topological Euler characteristic $\chi(T) = 1 - 4 + 6 - 4 + 1 = 0$. Choosing a positively oriented $\mathbb{Z}$-basis $(e_1, e_2, e_3, e_4)$ of $H^1(T, \mathbb{Z}) \cong \mathbb{Z}^4$, the wedge-product pairing on $H^2(T, \mathbb{Z}) = \bigwedge^2 H^1(T, \mathbb{Z}) \cong \mathbb{Z}^6$ pairs $(e_1 \wedge e_2, e_3 \wedge e_4)$, $(e_1 \wedge e_3, -e_2 \wedge e_4)$, and $(e_1 \wedge e_4, e_2 \wedge e_3)$ into three orthogonal hyperbolic planes $U^{\oplus 3}$, giving signature $(b_2^+, b_2^-) = (3, 3)$ and $\tau(T) = 0$ (matching the Hodge index formula $b_2^+ = 2h^{2,0} + 1 = 3$ and $b_2^- = h^{1,1} - 1 = 3$).

## Depends on

- [Cohomology and Hodge diamond of a complex torus](cohomology-and-hodge-diamond-of-a-complex-torus.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Proof depends on

- [Cohomology and Hodge diamond of a complex torus](cohomology-and-hodge-diamond-of-a-complex-torus.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Sources

- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 2, §6, pp. 301–304.
- W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, [*Compact Complex Surfaces*](https://doi.org/10.1007/978-3-642-57739-0), 2nd ed., Ergebnisse der Mathematik 4, Springer, 2004, Ch. V, §3, pp. 186–187.
- C. Birkenhake and H. Lange, [*Complex Abelian Varieties*](https://doi.org/10.1007/978-3-662-06307-1), 2nd ed., Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, §1.3–§1.4.

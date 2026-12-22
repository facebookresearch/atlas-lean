# Lefschetz $(1,1)$ verification and Néron–Severi group of $E_1 \times E_2$

For two complex elliptic curves $E_1$ and $E_2$, the Lefschetz $(1,1)$ theorem identifies $\mathrm{NS}(E_1 \times E_2) = H^2(E_1 \times E_2, \mathbb{Z}) \cap H^{1,1}(E_1 \times E_2)$ orthogonally as the hyperbolic plane $\mathbb{Z}[E_1 \times \{0\}] \oplus \mathbb{Z}[\{0\} \times E_2]$ plus $\operatorname{Hom}(E_1, E_2)$ endowed with the negative-definite quadratic form $-2\deg$.

Let $E_j = \mathbb{C} / \Lambda_j$ with $\Lambda_j = \mathbb{Z} + \mathbb{Z}\tau_j$ ($\operatorname{Im} \tau_j > 0$, $j = 1, 2$), and set $T = E_1 \times E_2$. Write real coordinates $(x_j, y_j) \in (\mathbb{R}/\mathbb{Z})^2$ with $z_j = x_j + \tau_j y_j$, so $dx_j \wedge dy_j = \frac{i}{2\operatorname{Im}\tau_j} dz_j \wedge d\bar z_j$ is the positively oriented fundamental $2$-form of $E_j$. By the Künneth theorem, $H^2(E_1 \times E_2, \mathbb{Z}) \cong \mathbb{Z}^6$ has basis

$$e_1 = dx_1 \wedge dy_1, \quad e_2 = dx_2 \wedge dy_2, \quad dx_1 \wedge dx_2, \quad dx_1 \wedge dy_2, \quad dy_1 \wedge dx_2, \quad dy_1 \wedge dy_2,$$

where $e_2 = \mathrm{cl}(F_1)$ for $F_1 = E_1 \times \{0\}$ and $e_1 = \mathrm{cl}(F_2)$ for $F_2 = \{0\} \times E_2$.

1. **Explicit $(1,1)$ equation.** A real class $\gamma = a_1 e_2 + a_2 e_1 + c_{11} dx_1 \wedge dx_2 + c_{12} dx_1 \wedge dy_2 + c_{21} dy_1 \wedge dx_2 + c_{22} dy_1 \wedge dy_2$ lies in $H^{1,1}(E_1 \times E_2)$ if and only if $\gamma \wedge (dz_1 \wedge dz_2) = 0$ in $H^4(E_1 \times E_2, \mathbb{C})$ (since $H^{2,0} = \mathbb{C}\,dz_1 \wedge dz_2$ pairs nondegenerately with $H^{0,2}$). Expanding $dz_1 \wedge dz_2 = (dx_1 + \tau_1 dy_1) \wedge (dx_2 + \tau_2 dy_2)$ yields

$$\gamma \wedge (dz_1 \wedge dz_2) = (-c_{11}\tau_1\tau_2 + c_{12}\tau_1 + c_{21}\tau_2 - c_{22})\, dx_1 \wedge dy_1 \wedge dx_2 \wedge dy_2,$$

so $\gamma \in H^2(E_1 \times E_2, \mathbb{Z}) \cap H^{1,1}(E_1 \times E_2)$ if and only if $c_{22} - c_{12}\tau_1 - c_{21}\tau_2 + c_{11}\tau_1\tau_2 = 0$.
2. **Bijection with $\operatorname{Hom}(E_1, E_2)$.** A homomorphism $\phi \in \operatorname{Hom}(E_1, E_2)$ is given by multiplication by $\alpha \in \mathbb{C}$ satisfying $\alpha \cdot 1 = a + b\tau_2$ and $\alpha \cdot \tau_1 = c + d\tau_2$ ($a, b, c, d \in \mathbb{Z}$), which holds if and only if $c - a\tau_1 + d\tau_2 - b\tau_1\tau_2 = 0$. Integrating over the graph $\Gamma_\phi = \{(z, \phi(z)) : z \in E_1\}$ gives its exact Poincaré dual class:

$$\mathrm{cl}(\Gamma_\phi) = (ad - bc)\, e_1 + e_2 + b\, dx_1 \wedge dx_2 - a\, dx_1 \wedge dy_2 + d\, dy_1 \wedge dx_2 - c\, dy_1 \wedge dy_2,$$

where $\deg(\phi) = ad - bc \ge 0$, $F_1 \cdot \Gamma_\phi = \deg(\phi)$, $F_2 \cdot \Gamma_\phi = 1$, and $\Gamma_\phi^2 = 0$.
3. **Orthogonal Néron–Severi lattice.** Sending $\phi \mapsto v_\phi := \mathrm{cl}(\Gamma_\phi) - \deg(\phi)\,[F_2] - [F_1]$ defines a $\mathbb{Z}$-linear isomorphism onto $([F_1], [F_2])^\perp \cap \mathrm{NS}(E_1 \times E_2)$ with $v_\phi^2 = -2\deg(\phi)$, yielding the orthogonal lattice decomposition

$$\mathrm{NS}(E_1 \times E_2) \cong \bigl(\mathbb{Z}[F_1] \oplus \mathbb{Z}[F_2]\bigr) \perp \bigl(\operatorname{Hom}(E_1, E_2),\; -2\deg\bigr),$$

and hence the Picard rank formula $\rho(E_1 \times E_2) = 2 + \operatorname{rank}_{\mathbb{Z}} \operatorname{Hom}(E_1, E_2)$.

## Depends on

- [Explicit Hodge diamond and intersection lattice of a complex 2-torus](worked-hodge-diamond-of-complex-two-torus.md)
- [Lefschetz $(1,1)$ theorem](../algebraic-cycles-and-lefschetz/lefschetz-one-one-theorem.md)
- [Künneth formula for de Rham cohomology](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/kunneth-formula-de-rham.md)
- [Isogeny of elliptic curves](../../elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)

## Proof depends on

- [Explicit Hodge diamond and intersection lattice of a complex 2-torus](worked-hodge-diamond-of-complex-two-torus.md)
- [Lefschetz $(1,1)$ theorem](../algebraic-cycles-and-lefschetz/lefschetz-one-one-theorem.md)
- [Künneth formula for de Rham cohomology](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/kunneth-formula-de-rham.md)
- [Isogeny of elliptic curves](../../elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)

## Sources

- C. Birkenhake and H. Lange, [*Complex Abelian Varieties*](https://doi.org/10.1007/978-3-662-06307-1), 2nd ed., Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, §11.5, Theorem 11.5.1.
- T. Shioda and N. Mitani, *Singular abelian surfaces and binary quadratic forms*, in *Classification of Algebraic Varieties and Compact Complex Manifolds*, [Lecture Notes in Mathematics 412, Springer, 1974, pp. 259–287](https://doi.org/10.1007/BFb0066163), §1–§2.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.2.2, pp. 166–168.

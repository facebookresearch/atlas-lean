# Non-Euclidean Koiter stretching-and-bending plate functional

The reduced two-dimensional energy of a thin isotropic non-Euclidean plate of thickness $h > 0$ decomposes into an $O(h)$ in-plane stretching energy measuring deviation from the target metric $\bar a$ and an $O(h^3)$ bending energy measuring deviation from the target second fundamental form $\bar b$.

**Definition.** Let $\omega \subset \mathbb{R}^2$ be a bounded open midplane domain with smooth target first fundamental form $\bar a \colon \overline{\omega} \to \operatorname{Sym}^+_2(\mathbb{R})$ and smooth target second fundamental form $\bar b \colon \overline{\omega} \to \operatorname{Sym}_2(\mathbb{R})$. Fix thickness $h > 0$, Young's modulus $Y > 0$, and Poisson's ratio $\nu \in (-1, 1/2)$. For any symmetric $2 \times 2$ tensor $M$ on $T_x \omega$, define the isotropic quadratic form with respect to $\bar a$ by

$$
Q_2(M; \bar a) = \frac{Y}{1 - \nu^2} \left[ (1 - \nu) \operatorname{tr}\bigl((\bar a^{-1} M)^2\bigr) + \nu \bigl(\operatorname{tr}(\bar a^{-1} M)\bigr)^2 \right].
$$

For a smooth immersion $y \colon \overline{\omega} \to \mathbb{R}^3$ with induced first and second fundamental forms $a = (\nabla y)^{\mathsf{T}} \nabla y$ and $b = (\partial_\alpha \partial_\beta y \cdot \mathbf{N})$, the **non-Euclidean Koiter plate energy** is

$$
E_h^{\mathrm{NE}}[y] = \frac{h}{8} \int_\omega Q_2(a - \bar a; \bar a)\, \sqrt{\det \bar a}\, dx + \frac{h^3}{24} \int_\omega Q_2(b - \bar b; \bar a)\, \sqrt{\det \bar a}\, dx.
$$

Because $Y > 0$ and $|\nu| < 1$, the denominator $1 - \nu^2 > 0$ never vanishes, and the stretching and bending integrands define nonnegative quadratic forms in $a - \bar a$ and $b - \bar b$.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Bulk and shear moduli from Young's modulus and Poisson's ratio](../../isotropic-elastic-energy/bulk-and-shear-moduli-from-young-s-modulus-and-poisson-s-ratio.md)

## Proof depends on

None.

## Sources

- E. Efrati, E. Sharon, and R. Kupferman, "Elastic theory of unconstrained non-Euclidean plates", *Journal of the Mechanics and Physics of Solids* 57 (2009), 762–775, Section 3, Eqs. (3.5)–(3.7), [doi:10.1016/j.jmps.2008.12.004](https://doi.org/10.1016/j.jmps.2008.12.004).

# Fuchsian group signature, Gauss–Bonnet area formula, and Siegel's minimal-area bound

Every finitely generated Fuchsian group $\Gamma$ of finite covolume with signature $(g; m_1, \dots, m_r; s)$ satisfies the hyperbolic Gauss–Bonnet orbifold area formula, attaining Siegel's universal positive minimum $\operatorname{Area}(\mathbb{H}^2 / \Gamma) = \pi/21$ uniquely at the $(2, 3, 7)$-triangle group.

Let $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$ be a Fuchsian group of finite covolume. Its quotient $\mathbb{H}^2 / \Gamma$ is a hyperbolic $2$-orbifold of finite type determined by its **signature** $(g; m_1, \dots, m_r; s)$, where $g \ge 0$ is the genus of the underlying compactified surface, $m_1, \dots, m_r \ge 2$ are the orders of the $r \ge 0$ conjugacy classes of maximal finite elliptic cyclic subgroups (cone points), and $s \ge 0$ is the number of conjugacy classes of maximal parabolic subgroups (cusps).

**Theorem (Gauss–Bonnet for Fuchsian Groups; Siegel, 1945).**

1. (**Orbifold area formula.**) The hyperbolic area of any finite-sided Dirichlet polygon $D_p(\Gamma)$ equals

    $$
    \operatorname{Area}\bigl(\mathbb{H}^2 / \Gamma\bigr) = 2\pi \left(2g - 2 + s + \sum_{i=1}^{r} \left(1 - \frac{1}{m_i}\right)\right) > 0.
    $$

2. (**Poincaré existence criterion.**) Conversely, every signature $(g; m_1, \dots, m_r; s)$ of integers $g, r, s \ge 0$ and $m_i \ge 2$ with $2g - 2 + s + \sum_{i=1}^r (1 - 1/m_i) > 0$ is realized by a finite-covolume Fuchsian group (cocompact if and only if $s = 0$).

3. (**Siegel's minimal-area theorem.**) Over all finite-covolume Fuchsian groups $\Gamma \le \mathrm{PSL}_2(\mathbb{R})$,

    $$
    \operatorname{Area}\bigl(\mathbb{H}^2 / \Gamma\bigr) \ge \frac{\pi}{21},
    $$

    with equality if and only if $\Gamma$ has signature $(0; 2, 3, 7; 0)$, i.e., $\Gamma$ is conjugate to the $(2, 3, 7)$-triangle group $\Delta(2, 3, 7)$ presented by $x^2 = y^3 = z^7 = xyz = 1$ (yielding Hurwitz's bound $|\operatorname{Aut}(S_g)| \le 84(g - 1)$ for compact Riemann surfaces of genus $g \ge 2$).

**Verification of the minimum.** For signature $(0; 2, 3, 7; 0)$, the bracketed factor evaluates to

$$
2(0) - 2 + 0 + \left(1 - \frac{1}{2}\right) + \left(1 - \frac{1}{3}\right) + \left(1 - \frac{1}{7}\right) = -2 + \frac{1}{2} + \frac{2}{3} + \frac{6}{7} = \frac{1}{42},
$$

so $2\pi \cdot \tfrac{1}{42} = \tfrac{\pi}{21}$.

## Depends on

- [Fuchsian groups and Dirichlet fundamental polygons](fuchsian-groups-and-dirichlet-polygons.md)
- [Classification of closed surfaces](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)

## Proof depends on

- [Fuchsian groups and Dirichlet fundamental polygons](fuchsian-groups-and-dirichlet-polygons.md)
- [Classification of closed surfaces](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)

## Sources

- Carl Ludwig Siegel, *Some remarks on discontinuous groups*, Annals of Mathematics 46 (1945), 708–718, [DOI 10.2307/1969206](https://doi.org/10.2307/1969206).
- Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago Press, 1992, ISBN 978-0-226-42583-2, Chapter 4, Theorems 4.3.1 and 4.3.2.
- Alan F. Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91, Springer, 1983, [DOI 10.1007/978-1-4612-1146-4](https://doi.org/10.1007/978-1-4612-1146-4), Section 10.4, Theorem 10.4.3.

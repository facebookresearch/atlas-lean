# Kodaira embedding theorem

A compact complex manifold admits a holomorphic embedding into complex projective space $\mathbb{CP}^N$ if and only if it carries a Hodge metric, equivalently a holomorphic line bundle whose first Chern class is represented by a Kähler form.

Let $X$ be a compact connected complex manifold of complex dimension $n \ge 1$. A Kähler form $\omega$ on $X$ is a **Hodge form** (and $(X, \omega)$ is a **Hodge manifold**) if its de Rham cohomology class $[\omega] \in H^2(X, \mathbb{R})$ is integral, meaning it lies in the image of $H^2(X, \mathbb{Z}) \to H^2(X, \mathbb{R})$. A holomorphic line bundle $L \to X$ is **positive** if it admits a smooth Hermitian fiber metric $h$ whose Chern curvature form $\Theta(L, h) = -\partial\bar\partial \log h$ satisfies that $\frac{i}{2\pi}\Theta(L, h)$ is a Kähler form on $X$.

Then the following three conditions on $X$ are equivalent:

1. $X$ admits a holomorphic embedding into $\mathbb{CP}^N$ for some integer $N \ge 0$ (and hence is a smooth complex projective algebraic variety by Chow's theorem).
2. $X$ admits a positive holomorphic line bundle $L$ (in which case $L^{\otimes m}$ is very ample for all sufficiently large integers $m \ge m_0$).
3. $X$ admits a Hodge metric, i.e., a Kähler form $\omega$ with $[\omega] \in \operatorname{im}(H^2(X, \mathbb{Z}) \to H^2(X, \mathbb{R}))$.

The implication $(1) \Rightarrow (2) \Rightarrow (3)$ pulls back the Fubini–Study form $\omega_{\mathrm{FS}}$ on $\mathbb{CP}^N$; the converse $(3) \Rightarrow (2)$ constructs $L$ via the exponential sheaf sequence and the $\partial\bar\partial$-lemma, and $(2) \Rightarrow (1)$ separates points and tangent vectors on $X$ by applying analytic Kodaira–Nakano vanishing for positive line bundles to the blow-up of $X$ at one or two points.

## Depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](frolicher-degeneration-and-ddbar-lemma.md)
- [Kodaira–Akizuki–Nakano vanishing for positive line bundles on compact Kähler manifolds](kodaira-nakano-vanishing-for-positive-bundles.md)

## Proof depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma](frolicher-degeneration-and-ddbar-lemma.md)
- [Kodaira–Akizuki–Nakano vanishing for positive line bundles on compact Kähler manifolds](kodaira-nakano-vanishing-for-positive-bundles.md)
- [Exponential sheaf sequence and the first Chern class](../algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md)
- [Blow-ups along smooth centres and total transforms](../../birational-geometry/resolution-of-singularities/blow-ups-along-smooth-centres.md)

## Sources

- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 1, §4, pp. 181–191.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §5.3, Theorem 5.3.1.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.1.3, Theorem 7.11.
- K. Kodaira, *On Kähler varieties of restricted type (an intrinsic characterization of algebraic varieties)*, [Ann. of Math. 60 (1954), 28–48](https://doi.org/10.2307/1969701), Theorem 4.

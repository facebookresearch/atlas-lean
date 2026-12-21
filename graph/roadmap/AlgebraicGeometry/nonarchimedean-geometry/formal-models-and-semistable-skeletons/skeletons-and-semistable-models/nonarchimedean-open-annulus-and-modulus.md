# Non-Archimedean open annulus, modulus, and canonical skeleton

An open Berkovich annulus $A(r_1, r_2) = \{x \in \mathbb{A}_K^{1,\mathrm{an}} : r_1 < |T|_x < r_2\}$ ($0 < r_1 < r_2$) has well-defined logarithmic modulus $\log(r_2/r_1) > 0$ and canonical skeleton isometric to $(0, \log(r_2/r_1))$.

Let $(K, |\cdot|)$ be a complete algebraically closed non-Archimedean valued field with nontrivial valuation, and let $0 < r_1 < r_2 < \infty$ be real numbers. The **standard open annulus** of radii $r_1, r_2$ is the open analytic domain

$$A(r_1, r_2) = \{ x \in \mathbb{A}_K^{1,\mathrm{an}} : r_1 < |T|_x < r_2 \}.$$

Any $K$-analytic space isomorphic to $A(r_1, r_2)$ is called an **open annulus** of **modulus**

$$\operatorname{mod}(A) = \log(r_2 / r_1) \in (0, \infty),$$

which is an isomorphism invariant of $A$ (independent of the choice of coordinate $T$ up to automorphism of $A$). The **skeleton** of $A(r_1, r_2)$ is the open segment of Gauss points

$$\Sigma(A(r_1, r_2)) = \{ \zeta_{0, r} : r_1 < r < r_2 \} \subset A(r_1, r_2),$$

equipped with the hyperbolic metric $\rho_{\mathbb{H}}(\zeta_{0, r}, \zeta_{0, s}) = |\log r - \log s|$, making $\Sigma(A)$ isometric to the open interval $(0, \operatorname{mod}(A))$. When $r_1 = |\varpi| < 1 = r_2$, $A(|\varpi|, 1)$ is the formal fiber of the ordinary double point $x = y = 0$ on $\operatorname{Spf}(K^\circ\langle x, y \rangle / (xy - \varpi))$.

## Depends on

- [Berkovich affine line and projective line](../../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-affine-and-projective-line.md)
- [Real tree structure and hyperbolic metric on the Berkovich projective line](../../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/real-tree-structure-of-berkovich-projective-line.md)
- [Annulus](../../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/component-charts-and-annuli-of-a-semistable-redu/annulus.md)

## Proof depends on

None.

## Sources

- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 2.2, pp. 69–71.
- Siegfried Bosch and Werner Lütkebohmert, *Stable reduction and uniformization of abelian varieties I*, Mathematische Annalen 270 (1985), 349–379 ([doi:10.1007/BF01473432](https://doi.org/10.1007/BF01473432)), Section 2, Proposition 2.2, pp. 354–356.

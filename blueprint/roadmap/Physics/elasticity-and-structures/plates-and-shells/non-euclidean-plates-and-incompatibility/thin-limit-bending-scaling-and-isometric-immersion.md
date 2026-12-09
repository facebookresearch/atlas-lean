# Thin-limit energy scaling dichotomy for non-Euclidean plates

As the thickness $h \downarrow 0$ of a non-Euclidean elastic plate with midplane target metric $\bar a$, the thickness-rescaled elastic energy $\inf \mathcal{E}^h$ scales as $O(h^2)$ (total 3D energy $O(h^3)$) if and only if $(\omega, \bar a)$ admits a $W^{2,2}$ isometric immersion into $\mathbb{R}^3$.

**Theorem (Lewicka–Pakzad).** Under the hypotheses of the 3D-to-2D non-Euclidean Kirchhoff $\Gamma$-convergence theorem on $\Omega_h = \omega \times (-h/2, h/2)$ with target metric $\bar g(x', x_3) = \operatorname{diag}(\bar a(x'), 1)$, thickness-rescaled energy

$$
\mathcal{E}^h[y] = \frac{1}{h} \int_{\Omega_h} W\bigl(\nabla y(x)\, \bar g(x)^{-1/2}\bigr)\, \sqrt{\det \bar g(x)}\, dx,
$$

and isometric-immersion class $\mathcal{A}_{\bar a} = \{u \in W^{2,2}(\omega; \mathbb{R}^3) : (\nabla u)^{\mathsf{T}} \nabla u = \bar a \text{ a.e. in } \omega\}$:

**1. (Kirchhoff bending regime.)** There exist $C > 0$ and $h_0 > 0$ such that $\inf_{y \in W^{1,2}(\Omega_h; \mathbb{R}^3)} \mathcal{E}^h[y] \le C h^2$ (total 3D energy $O(h^3)$) for all $h \in (0, h_0)$ if and only if $\mathcal{A}_{\bar a} \neq \emptyset$.

**2. (Obstruction to $O(h^3)$ relaxation.)** If $\mathcal{A}_{\bar a} = \emptyset$, then $\lim_{h \downarrow 0} h^{-2} \inf_{y} \mathcal{E}^h[y] = +\infty$, so residual stretching energy cannot relax to the $O(h^3)$ Kirchhoff bending level.

## Depends on

- [Gamma-convergence of 3D non-Euclidean elasticity to Kirchhoff plate theory](kirchhoff-plate-gamma-convergence-for-non-euclidean-plates.md)
- [Gauss Theorema Egregium obstruction to flat stress-free embeddings](gauss-theorema-egregium-obstruction-to-stress-free-embedding.md)

## Proof depends on

- [Gamma-convergence of 3D non-Euclidean elasticity to Kirchhoff plate theory](kirchhoff-plate-gamma-convergence-for-non-euclidean-plates.md)
- [Gauss Theorema Egregium obstruction to flat stress-free embeddings](gauss-theorema-egregium-obstruction-to-stress-free-embedding.md)
- [Riemann curvature incompatibility and positive residual stress](riemann-incompatibility-tensor-and-residual-stress.md)

## Sources

- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", *ESAIM: Control, Optimisation and Calculus of Variations* 17 (2011), 1158–1173, Theorem 1.2 and Corollary 1.3, [doi:10.1051/cocv/2010039](https://doi.org/10.1051/cocv/2010039).

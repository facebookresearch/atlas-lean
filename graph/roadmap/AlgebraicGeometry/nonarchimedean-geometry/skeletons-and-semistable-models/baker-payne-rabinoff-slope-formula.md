# Non-Archimedean Poincaré–Lelong slope formula on curve skeletons

For a nonzero rational function $f \in K(X)^\times$ on a smooth projective curve $X/K$, $F = -\log|f|$ is piecewise $\mathbb{Z}$-affine on a semistable skeleton $\Sigma$ and its sum of outgoing slopes at $x \in \Sigma$ equals minus the retracted divisor multiplicity.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field, let $X$ be a smooth proper connected curve over $K$, and let $f \in K(X)^\times$ be a nonzero rational function with divisor $\operatorname{div}(f) = \sum_{P \in X(K)} \operatorname{ord}_P(f) [P]$. Let $\mathcal{X}$ be a semistable model of $(X, D)$ where $D \subset X(K)$ is a finite set containing $\operatorname{supp}(\operatorname{div}(f))$, let $\Sigma = \Sigma(X, \mathcal{X}) \subset X^{\mathrm{an}}$ be its compact leg-free skeleton with retraction $\tau : X^{\mathrm{an}} \to \Sigma$, and let $\Sigma_D = \Sigma(X, \mathcal{X}, D) \subset (X \setminus D)^{\mathrm{an}}$ be $\Sigma(X, \mathcal{X})$ augmented by the open rays toward $D$ with retraction $\tau_D : (X \setminus D)^{\mathrm{an}} \to \Sigma_D$. Set $F(x) = -\log|f|_x$ for $x \in (X \setminus D)^{\mathrm{an}}$. Then:

1. (**Piecewise $\mathbb{Z}$-affinity and constancy on ball fibers.**) $F$ factors through $\tau_D$ as $F = F \circ \tau_D$ on $(X \setminus D)^{\mathrm{an}}$, and $F|_{\Sigma_D}$ is continuous and piecewise affine with integer slopes along every edge and ray of $\Sigma_D$, with outgoing slope $+\operatorname{ord}_P(f)$ along the ray toward each $P \in D$.
2. (**Slope formula and harmonicity.**) On $\Sigma_D$, $F$ is harmonic: $\sum_{v \in T_x \Sigma_D} d_v F(x) = 0$ at every $x \in \Sigma_D$. Equivalently, restricting to the compact leg-free skeleton $\Sigma$, at every $x \in \Sigma$:

$$\sum_{v \in T_x \Sigma} d_v F(x) = -\sum_{P \in \tau^{-1}(x) \cap D} \operatorname{ord}_P(f).$$

3. (**Edge-slope matching.**) For each Type II vertex $x \in \Sigma$ corresponding to a component $C_x$ of $\mathcal{X}_s$, choosing $c \in K^\times$ with $|c| = |f|_x^{-1}$ (so $|cf|_x = 1$) yields a nonzero rational function $\widetilde{cf} \in \tilde{K}(C_x)^\times$ whose order of vanishing at the point of $C_x$ corresponding to $v \in T_x X^{\mathrm{an}}$ equals the outgoing slope $d_v F(x)$.

## Depends on

- [Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)](metric-graph-and-vertex-weighted-skeleton.md)
- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)
- [Minimal canonical skeleton of a punctured Berkovich curve](minimal-skeleton-of-a-berkovich-curve.md)

## Proof depends on

- [Formal-fiber decomposition of a semistable Berkovich curve](semistable-decomposition-of-berkovich-curve.md)
- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)

## Sources

- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Theorem 5.15 (Slope Formula), pp. 93–96.
- Amaury Thuillier, *Théorie du potentiel sur les courbes en géométrie analytique non archimédienne. Applications à la théorie d'Arakelov*, Ph.D. thesis, Université de Rennes 1, 2005, Proposition 3.3.15.

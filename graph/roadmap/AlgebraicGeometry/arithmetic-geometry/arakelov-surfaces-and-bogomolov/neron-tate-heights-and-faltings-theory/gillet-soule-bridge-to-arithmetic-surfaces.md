# Compatibility of Arakelov surface intersections with Gillet–Soulé Chow groups

On a regular arithmetic surface $\mathcal{X}/\mathcal{O}_K$, the Gillet–Soulé arithmetic intersection product $\widehat{\operatorname{CH}}^1(\mathcal{X}) \times \widehat{\operatorname{CH}}^1(\mathcal{X}) \to \widehat{\operatorname{CH}}^2(\mathcal{X}) \xrightarrow{\widehat{\deg}} \mathbb{R}$ restricts on admissible Hermitian line bundles to Arakelov's surface intersection pairing.

**Theorem (Gillet–Soulé, 1990 — Compatibility on arithmetic surfaces).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface of generic genus $g \ge 1$ (viewed as a regular projective arithmetic variety of absolute dimension $2$ over $\mathbb{Z}$). Let $\widehat{\operatorname{CH}}^p(\mathcal{X})$ ($p \in \{0, 1, 2\}$) denote the Gillet–Soulé arithmetic Chow groups, and let $\hat{c}_1 \colon \widehat{\operatorname{Pic}}(\mathcal{X}) \xrightarrow{\sim} \widehat{\operatorname{CH}}^1(\mathcal{X})$ be the canonical first arithmetic Chern class isomorphism. Then:

1. (**Admissible embedding**) The Arakelov divisor class group $\widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X})$ embeds into $\widehat{\operatorname{CH}}^1(\mathcal{X})$ by sending an Arakelov divisor $D = D_{\mathrm{fin}} + \sum_\sigma \lambda_\sigma F_\sigma$ to the arithmetic cycle class $[(D_{\mathrm{fin}}, g_D)] \in \widehat{\operatorname{CH}}^1(\mathcal{X})$, where $g_D$ is the admissible Green current satisfying $dd^c g_D + \delta_{D_\infty} = \deg(D|_{X_K})\,\mu_\sigma$ and $\int_{X_\sigma} g_D\,\mu_\sigma = 2\lambda_\sigma$;
2. (**Equality of pairings**) For every pair of Arakelov admissible Hermitian line bundles $\overline{\mathcal{L}}_1, \overline{\mathcal{L}}_2 \in \widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X})$,

$$
\widehat{\deg}\Bigl(\hat{c}_1(\overline{\mathcal{L}}_1) \cdot \hat{c}_1(\overline{\mathcal{L}}_2)\Bigr) = \bigl(\overline{\mathcal{L}}_1 \cdot \overline{\mathcal{L}}_2\bigr)_{\mathrm{Ar}},
$$

where the left-hand side is the Gillet–Soulé arithmetic degree of the star-product intersection class in $\widehat{\operatorname{CH}}^2(\mathcal{X})$ and the right-hand side is Arakelov's intersection pairing.

## Proof sketch

For two admissible cycles $(D_1, g_1)$ and $(D_2, g_2)$ whose finite parts intersect properly on $\mathcal{X}$, the Gillet–Soulé product class in $\widehat{\operatorname{CH}}^2(\mathcal{X})$ is represented by $(D_1 \cdot D_2, g_1 * g_2)$, where the star product satisfies $g_1 * g_2 = g_1 \delta_{D_2} + \omega_1 \wedge g_2$. Taking the arithmetic degree $\widehat{\deg}$ yields $\sum_{x} i_x(D_1, D_2) \log \#\kappa(x) + \frac{1}{2} \sum_\sigma \int_{X_\sigma} (g_1 \delta_{D_2} + \deg(D_1)\,\mu_\sigma \wedge g_2)$. Substituting $g_1(z) = -2\,\mathrm{gr}_{X_\sigma}(D_1, z) + 2\lambda_{1,\sigma}$ (matching the normalization $dd^c(\log |z|^2) = \delta_0$) and $\int_{X_\sigma} \mathrm{gr}_{X_\sigma}(D_2, \cdot)\,\mu_\sigma = 0$ reproduces Arakelov's formula term for term.

## Depends on

- [Invariance of the Arakelov pairing under linear equivalence](../arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [Arithmetic Chow groups](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-chow-group.md)
- [Arithmetic intersection product](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-product.md)
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)

## Proof depends on

- [Invariance of the Arakelov pairing under linear equivalence](../arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md)
- [Arithmetic intersection product](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-product.md)
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)
- [Poincaré–Lelong formula on arithmetic cycles](../../../arakelov-geometry/arithmetic-intersection-theory/poincare-lelong-formula-on-arithmetic-cycles.md)

## Sources

- Henri Gillet and Christophe Soulé, *Arithmetic intersection theory*, Publications Mathématiques de l'IHÉS 72 (1990), 93–174, §5.1 (5.1.3(ii) and 5.1.4), <https://doi.org/10.1007/BF02699132>.
- Christophe Soulé (with D. Abramovich, J.-F. Burnol, and J. Kramer), *Lectures on Arakelov Geometry*, Cambridge Studies in Advanced Mathematics 33, Cambridge University Press, 1992, Chapter III, §4, <https://doi.org/10.1017/CBO9780511623950>.

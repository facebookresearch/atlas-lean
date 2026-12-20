# Admissible Hermitian line bundles and Arakelov divisors on an arithmetic surface

On a regular arithmetic surface $\mathcal{X}/\mathcal{O}_K$ of generic genus $g \ge 1$, an Arakelov admissible Hermitian line bundle carries smooth metrics at every complex embedding whose curvature forms are proportional to the canonical Arakelov $(1,1)$-forms $\mu_\sigma$, corresponding to Arakelov divisors with real archimedean fiber components.

**Definition (Admissible Hermitian line bundles and Arakelov divisors).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface whose generic fiber $X_K$ has genus $g \ge 1$. For each embedding $\sigma \colon K \hookrightarrow \mathbb{C}$, let $X_\sigma = \mathcal{X} \times_{\mathcal{O}_K, \sigma} \mathbb{C}$ be the associated compact connected Riemann surface of genus $g$ with its canonical Arakelov $(1,1)$-form $\mu_\sigma$ ($\int_{X_\sigma} \mu_\sigma = 1$) and Arakelov–Green function $g_\sigma$.

1. A **Hermitian line bundle** $\overline{\mathcal{L}} = (\mathcal{L}, (\|\cdot\|_\sigma)_\sigma)$ on $\mathcal{X}$ (with metrics invariant under complex conjugation $F_\infty$) is **Arakelov admissible** if for every $\sigma \colon K \hookrightarrow \mathbb{C}$, the first Chern form $c_1(\mathcal{L}_\sigma, \|\cdot\|_\sigma) = \frac{\partial\bar{\partial}}{2\pi i} \log \|s\|_\sigma^2 = \frac{\partial\bar{\partial}}{\pi i} \log \|s\|_\sigma$ (for any local nonvanishing holomorphic section $s$) satisfies

$$
c_1\bigl(\mathcal{L}_\sigma, \|\cdot\|_\sigma\bigr) = \deg(\mathcal{L}|_{X_K}) \cdot \mu_\sigma.
$$

The admissible metric on a given line bundle $\mathcal{L}$ is unique up to multiplying each $\|\cdot\|_\sigma$ by a positive constant $c_\sigma > 0$ (with $c_{\bar{\sigma}} = c_\sigma$). The isometry classes of admissible Hermitian line bundles form an abelian group $\widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X})$ under tensor product.
2. The group of **Arakelov divisors** on $\mathcal{X}$ is

$$
\widehat{\operatorname{Div}}_{\mathrm{Ar}}(\mathcal{X}) := \operatorname{Div}(\mathcal{X}) \oplus \Bigl(\bigoplus_{\sigma \colon K \hookrightarrow \mathbb{C}} \mathbb{R}\,F_\sigma\Bigr)^{F_\infty},
$$

where $F_\sigma$ is a formal symbol representing the archimedean fiber at $\sigma$, so an Arakelov divisor has the form $D = D_{\mathrm{fin}} + \sum_\sigma \lambda_\sigma F_\sigma$ with $\lambda_\sigma \in \mathbb{R}$ and $\lambda_{\bar{\sigma}} = \lambda_\sigma$. Every nonzero rational function $f \in K(X)^\times$ defines a **principal Arakelov divisor**

$$
\widehat{\operatorname{div}}(f) := \operatorname{div}_{\mathcal{X}}(f) + \sum_{\sigma \colon K \hookrightarrow \mathbb{C}} \left(-\int_{X_\sigma} \log |f|_\sigma\,\mu_\sigma\right) F_\sigma.
$$

Sending $D = D_{\mathrm{fin}} + \sum_\sigma \lambda_\sigma F_\sigma$ to $\mathcal{O}_{\mathcal{X}}(D_{\mathrm{fin}})$ equipped with the Arakelov metric scaled by $e^{-\lambda_\sigma}$ induces a canonical isomorphism $\widehat{\operatorname{Div}}_{\mathrm{Ar}}(\mathcal{X}) / \{\widehat{\operatorname{div}}(f)\} \xrightarrow{\sim} \widehat{\operatorname{Pic}}_{\mathrm{adm}}(\mathcal{X})$.

## Depends on

- [Regular arithmetic surface](regular-arithmetic-surface.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)
- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)

## Proof depends on

- [Regular arithmetic surface](regular-arithmetic-surface.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Sources

- Suren Ju. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Math. USSR Izvestiya 8 (1974), no. 6, 1167–1180, §2–§3, <https://doi.org/10.1070/IM1974v008n06ABEH002141>.
- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2, 387–424, §2, <https://doi.org/10.2307/2007043>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter IV, <https://doi.org/10.1007/978-1-4612-1031-3>.

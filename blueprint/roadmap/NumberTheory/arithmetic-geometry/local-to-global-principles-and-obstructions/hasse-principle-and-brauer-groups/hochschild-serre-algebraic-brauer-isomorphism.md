# Hochschild–Serre algebraic Brauer isomorphism

For a proper geometrically integral variety $X$ over a number field $K$, the Hochschild–Serre spectral sequence yields an isomorphism $\operatorname{Br}_1(X)/\operatorname{Br}_0(X) \cong H^1(K, \operatorname{Pic}(\overline{X}))$; when $X(\mathbb{A}_K) \ne \emptyset$, moreover $\operatorname{Br}(K) \hookrightarrow \operatorname{Br}_1(X)$ is injective.

**Theorem (Hochschild–Serre exact sequence for $\operatorname{Br}_1(X)$).** Let $K$ be a field with separable closure $K^{\mathrm{sep}}$ and let $X$ be a proper geometrically integral $K$-variety with $\overline{X} = X \times_K K^{\mathrm{sep}}$ (so $H^0(\overline{X}, \mathbb{G}_m) = (K^{\mathrm{sep}})^\times$). Then the low-degree terms of the Hochschild–Serre spectral sequence $E_2^{p,q} = H^p(K, H^q_{\mathrm{\acute{e}t}}(\overline{X}, \mathbb{G}_m)) \Rightarrow H^{p+q}_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m)$ yield an exact sequence

$$
0 \longrightarrow \operatorname{Pic}(X) \longrightarrow \operatorname{Pic}(\overline{X})^{G_K} \longrightarrow \operatorname{Br}(K) \longrightarrow \operatorname{Br}_1(X) \longrightarrow H^1\bigl(K, \operatorname{Pic}(\overline{X})\bigr) \longrightarrow H^3\bigl(K, (K^{\mathrm{sep}})^\times\bigr).
$$

Moreover, when $K$ is a number field:

1. $H^3(K, \overline{K}^\times) = 0$ by Tate's global cohomology theorem, so the map $\operatorname{Br}_1(X)/\operatorname{Br}_0(X) \to H^1(K, \operatorname{Pic}(\overline{X}))$ is always an isomorphism;
2. if $X(\mathbb{A}_K) \ne \emptyset$, then $\operatorname{Br}(K) \to \operatorname{Br}_1(X)$ is injective (by the Brauer–Hasse–Noether theorem, since evaluation at any adelic point splits $\operatorname{Br}(K) \to \bigoplus_v \operatorname{Br}(K_v)$), so $\operatorname{Br}_0(X) \cong \operatorname{Br}(K)$ and $\operatorname{Pic}(X) = \operatorname{Pic}(\overline{X})^{G_K}$.

## Depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](brauer-hasse-noether-exact-sequence.md)

## Proof depends on

- [Cohomological and Azumaya Brauer groups of a scheme](cohomological-brauer-group-of-a-scheme.md)
- [Brauer–Hasse–Noether exact sequence](brauer-hasse-noether-exact-sequence.md)

## Sources

- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §2.3, <https://doi.org/10.1017/CBO9780511549588>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §6.7, <https://doi.org/10.1090/gsm/186>.

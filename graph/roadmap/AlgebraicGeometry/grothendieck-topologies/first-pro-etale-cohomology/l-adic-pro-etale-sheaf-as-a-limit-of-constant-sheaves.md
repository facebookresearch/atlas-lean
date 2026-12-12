# The ℓ-adic pro-étale sheaf is the limit of the constant sheaves

Let $X$ be a scheme, $\ell$ a prime and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the
projection from the pro-étale site. Let $\hat{\mathbb{Z}}_\ell$ be the sheaf
$U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$ on $X_{\text{proét}}$ of
[Continuous Module Sheaf](../../not-yet-classified/continuous-adic-coefficients/continuous-module-sheaf.md).
The reductions $\mathbb{Z}_\ell \to \mathbb{Z}/\ell^n\mathbb{Z}$ identify it with the limit of the
constant sheaves:

$$\hat{\mathbb{Z}}_\ell = \varprojlim_n \nu^*(\mathbb{Z}/\ell^n\mathbb{Z}),$$

where $\nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$ is the constant sheaf $\mathbb{Z}/\ell^n\mathbb{Z}$ on
$X_{\text{proét}}$, the inverse image of the constant sheaf on $X_{\mathrm{et}}$
([Constant sheaves on the pro-étale site](constant-sheaves-on-the-pro-etale-site.md)).

This is the case $E = \mathbb{Q}_\ell$, $\mathcal{O}_E = \mathbb{Z}_\ell$, $\varpi = \ell$ of Bhatt and
Scholze's Lemma 6.8.2 (1), with their Definition 6.8.1 of $\mathcal{O}_{E,X}$ as the sheaf of
continuous maps to $\mathcal{O}_E$.

Bhatt and Scholze derive it from their Lemma 4.2.12, whose last assertion is item 1 of
[Constant sheaves on the pro-étale site](constant-sheaves-on-the-pro-etale-site.md) and which
reduces sections over quasi-compact and quasi-separated objects to continuous maps on the space of
connected components
([Continuous maps to a totally disconnected space factor through connected components](../continuous-maps-to-a-totally-disconnected-space.md)),
together with
[Continuous maps into the ℓ-adic integers as a limit](continuous-maps-into-the-l-adic-integers-as-a-limit.md)
for profinite sets.

## Depends on

- [Continuous Module Sheaf](../../not-yet-classified/continuous-adic-coefficients/continuous-module-sheaf.md),
  for the sheaf $U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$ on the pro-étale
  site
- [Constant sheaves on the pro-étale site](constant-sheaves-on-the-pro-etale-site.md), for the
  constant sheaves $\nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$

## Proof depends on

- [Constant sheaves on the pro-étale site](constant-sheaves-on-the-pro-etale-site.md), for
  $\mathcal{F}_T$ with $T = \mathbb{Z}/\ell^n\mathbb{Z}$ discrete as the constant sheaf
  $\nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$
- [Continuous maps to a totally disconnected space factor through connected components](../continuous-maps-to-a-totally-disconnected-space.md),
  for the reduction to continuous maps on connected components
- [Continuous maps into the ℓ-adic integers as a limit](continuous-maps-into-the-l-adic-integers-as-a-limit.md),
  for the identity on profinite sets

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2,
  <https://arxiv.org/abs/1309.1198v2>: Lemma 4.2.12, p. 30; §6.5, p. 49 (the notation
  $\hat{R} = \varprojlim R/\mathfrak{m}^n$ and its identification with the sheaf of Lemma 4.2.12 for
  $R$ with its $\mathfrak{m}$-adic topology); Definition 6.8.1 and Lemma 6.8.2 (1), p. 58, with its
  proof, p. 59. Published in Astérisque 369 (2015), 99–201 (the published version not read; the page
  numbers above are those of the arXiv version).
- The Stacks Project, Example 61.19.12 (Tag 0F6D), <https://stacks.math.columbia.edu/tag/099R>, for
  the constant sheaf as the inverse image of the étale constant sheaf.

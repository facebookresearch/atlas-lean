# The ℓ-adic pro-étale sheaf as a limit of constant sheaves

Let $X$ be a scheme, $\ell$ a prime and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the
projection from the pro-étale site. For a topological space $T$, the presheaf
$U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, T)$ is a sheaf $\mathcal{F}_T$ on
$X_{\text{proét}}$; when $T$ is totally disconnected and $U$ is quasi-compact and quasi-separated,
$\mathcal{F}_T(U) = \operatorname{Map}_{\mathrm{cont}}(\pi_0(U), T)$, and when $T$ is discrete,
$\mathcal{F}_T$ is the constant sheaf associated with $T$.

For $T = \mathbb{Z}_\ell$ this is the sheaf $\hat{\mathbb{Z}}_\ell$ of
[Continuous Module Sheaf](../l-adic-cohomology/continuous-adic-coefficients/continuous-module-sheaf.md),
$U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$. The reductions
$\mathbb{Z}_\ell \to \mathbb{Z}/\ell^n\mathbb{Z}$ identify it with the limit of the constant sheaves:

$$\hat{\mathbb{Z}}_\ell = \varprojlim_n \nu^*(\mathbb{Z}/\ell^n\mathbb{Z}),$$

where $\nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$ is the constant sheaf $\mathbb{Z}/\ell^n\mathbb{Z}$ on
$X_{\text{proét}}$, the inverse image of the constant sheaf on $X_{\mathrm{et}}$.

This is Bhatt and Scholze's Lemma 4.2.12 and the case $E = \mathbb{Q}_\ell$, $\mathcal{O}_E =
\mathbb{Z}_\ell$, $\varpi = \ell$ of their Lemma 6.8.2 (1).

## Expansion

The remaining identifications are:

- for a discrete space $T$, the isomorphism of $\mathcal{F}_T$ with the constant sheaf of
  value $T$ on $X_{\text{proét}}$;
- the natural isomorphism between $\nu^*$ of a constant étale sheaf and the constant
  pro-étale sheaf with the same value;
- for a topological space $S$, the bijection between continuous maps $S \to \mathbb{Z}_\ell$
  and families of continuous maps $S \to \mathbb{Z}/\ell^n\mathbb{Z}$ for $n \ge 1$ compatible
  with reduction, where each finite ring has the discrete topology.

## Depends on

- [The presheaf of continuous maps on schemes](continuous-map-presheaf.md), for the values
  and restriction maps of $\mathcal{F}_T$
- [The ring of p-adic integers](../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md),
  for the coefficient ring $\mathbb{Z}_\ell$
- [Continuous Module Sheaf](../l-adic-cohomology/continuous-adic-coefficients/continuous-module-sheaf.md),
  for the sheaf $U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$ on the pro-étale
  site
- [The constant sheaf on the small étale site](../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/constant-sheaf-on-the-small-etale-site.md),
  for the constant sheaves $\mathbb{Z}/\ell^n\mathbb{Z}$ on $X_{\mathrm{et}}$
- [Reduction Maps](../l-adic-cohomology/ell-adic-reduction-comparison/reduction-maps.md),
  for the reductions from $\mathbb{Z}_\ell$ and the transition maps between finite levels
- [Coefficient Map](../l-adic-cohomology/ell-adic-cohomology/coefficient-map.md), for the
  morphisms of pro-étale sheaves induced by continuous additive maps

## Proof depends on

- [Fpqc descent for continuous maps](fpqc-descent-for-continuous-maps.md), for the sheaf
  property of $U \mapsto \operatorname{Map}_{\mathrm{cont}}(U,T)$ in the big fpqc topology
- [The pro-étale topology is coarser than the fpqc topology](pro-etale-topology-and-fpqc-topology.md),
  for the inclusion of covering sieves on schemes
- [Continuous maps from a scheme to a totally disconnected space](continuous-maps-and-connected-components.md),
  for the bijection with continuous maps from $\pi_0(U)$
- [Continuous to ZMod Pow](../l-adic-cohomology/ell-adic-reduction-comparison/continuous-to-zmod-pow.md),
  for continuity of reduction modulo $\ell^n$

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2,
  <https://arxiv.org/abs/1309.1198v2>: Lemma 4.2.12 and its proof, p. 30; §6.5, p. 49 (the
  notation $\hat{R} = \varprojlim R/\mathfrak{m}^n$ and its identification with the sheaf of Lemma
  4.2.12 for $R$ with its $\mathfrak{m}$-adic topology); Definition 6.8.1 and Lemma 6.8.2 (1), p. 58,
  with its proof, p. 59. Published in Astérisque 369 (2015), 99–201 (the published version not
  read; the page numbers above are those of the arXiv version).

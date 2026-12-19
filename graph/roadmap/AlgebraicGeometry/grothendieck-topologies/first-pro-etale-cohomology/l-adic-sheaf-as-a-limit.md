# The ℓ-adic pro-étale sheaf as a limit of constant sheaves

Let $X$ be a scheme, $\ell$ a prime and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the
projection from the pro-étale site. For a topological space $T$, the presheaf
$U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, T)$ is a sheaf $\mathcal{F}_T$ on
$X_{\text{proét}}$; when $T$ is totally disconnected and $U$ is quasi-compact and quasi-separated,
$\mathcal{F}_T(U) = \operatorname{Map}_{\mathrm{cont}}(\pi_0(U), T)$, and when $T$ is discrete,
$\mathcal{F}_T$ is the constant sheaf associated with $T$.

For $T = \mathbb{Z}_\ell$ this is the sheaf $\hat{\mathbb{Z}}_\ell$ of
[Continuous Module Sheaf](../l-adic-cohomology/pro-tale-sheaves-with-adic-coefficients/continuous-adic-coefficients/continuous-module-sheaf.md),
$U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$. The reductions
$\mathbb{Z}_\ell \to \mathbb{Z}/\ell^n\mathbb{Z}$ identify it with the limit of the constant sheaves:

$$\hat{\mathbb{Z}}_\ell = \varprojlim_n \nu^*(\mathbb{Z}/\ell^n\mathbb{Z}),$$

where $\nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$ is the constant sheaf $\mathbb{Z}/\ell^n\mathbb{Z}$ on
$X_{\text{proét}}$, the inverse image of the constant sheaf on $X_{\mathrm{et}}$.

This is Bhatt and Scholze's Lemma 4.2.12 and the case $E = \mathbb{Q}_\ell$, $\mathcal{O}_E =
\mathbb{Z}_\ell$, $\varpi = \ell$ of their Lemma 6.8.2 (1).

## Expansion

This node is still to be broken down. A good expansion states and links:

- the sheaf property of $\mathcal{F}_T$, which reduces to the statement that a faithfully flat
  ind-étale map of rings $A \to B$ makes $\operatorname{Spec} A$ carry the quotient topology of
  $\operatorname{Spec} B$, through the constructible topology (the proof of Lemma 4.2.12);
- that for $T$ discrete $\mathcal{F}_T$ is the constant sheaf, and that the inverse image of a
  constant sheaf along $\nu$ is the constant sheaf;
- the identity
  $\operatorname{Map}_{\mathrm{cont}}(S, \mathbb{Z}_\ell) = \varprojlim_n \operatorname{Map}_{\mathrm{cont}}(S, \mathbb{Z}/\ell^n\mathbb{Z})$,
  by the universal property of the limit topology, which with Lemma 4.2.12 gives Lemma 6.8.2 (1).

## Depends on

- [Continuous Module Sheaf](../l-adic-cohomology/pro-tale-sheaves-with-adic-coefficients/continuous-adic-coefficients/continuous-module-sheaf.md),
  for the sheaf $U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$ on the pro-étale
  site

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2,
  <https://arxiv.org/abs/1309.1198v2>: Lemma 4.2.12 and its proof, p. 30; §6.5, p. 49 (the
  notation $\hat{R} = \varprojlim R/\mathfrak{m}^n$ and its identification with the sheaf of Lemma
  4.2.12 for $R$ with its $\mathfrak{m}$-adic topology); Definition 6.8.1 and Lemma 6.8.2 (1), p. 58,
  with its proof, p. 59. Published in Astérisque 369 (2015), 99–201 (the published version not
  read; the page numbers above are those of the arXiv version).

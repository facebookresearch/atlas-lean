# First pro-étale cohomology with ℓ-adic coefficients as a limit

Let $\ell$ be a prime and $X$ a scheme with
$H^0(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z}) = \mathbb{Z}/\ell^n\mathbb{Z}$ for every $n \ge 1$,
for instance a nonempty connected scheme. Let $\hat{\mathbb{Z}}_\ell$ be the sheaf
$U \mapsto \operatorname{Map}_{\mathrm{cont}}(U, \mathbb{Z}_\ell)$ on the pro-étale site
$X_{\text{proét}}$, and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the projection.

1. $\hat{\mathbb{Z}}_\ell = \varprojlim_n \nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$, and
   $H^1(X_{\text{proét}}, \hat{\mathbb{Z}}_\ell)$ is canonically the continuous étale cohomology
   $H^1_{\mathrm{cont}}(X_{\mathrm{et}}, (\mathbb{Z}/\ell^n\mathbb{Z})_n)$, the first cohomology of
   $R\varprojlim_n R\Gamma(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$.
2. The resulting map
   $H^1(X_{\text{proét}}, \hat{\mathbb{Z}}_\ell) \to \varprojlim_n H^1(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$
   is bijective: it is surjective with kernel
   $R^1\varprojlim_n H^0(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$, which vanishes because the
   transition maps $\mathbb{Z}/\ell^{n+1}\mathbb{Z} \to \mathbb{Z}/\ell^n\mathbb{Z}$ are surjective.

So the first pro-étale cohomology with coefficients $\hat{\mathbb{Z}}_\ell$ is the ℓ-adic first
cohomology $\varprojlim_n H^1(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$ of the classical theory.
For proper smooth schemes over an algebraically closed field of characteristic other than $\ell$,
the comparison in every degree is
[Integral ℓ-adic cohomology is the limit of its finite levels](../../not-yet-classified/comparison-bijective.md).

For 1, the first identity is
[The ℓ-adic pro-étale sheaf is the limit of the constant sheaves](l-adic-pro-etale-sheaf-as-a-limit-of-constant-sheaves.md).
The transition maps $\mathbb{Z}/\ell^{n+1}\mathbb{Z} \to \mathbb{Z}/\ell^n\mathbb{Z}$ of constant
sheaves on $X_{\mathrm{et}}$ are surjective, so
[Continuous étale cohomology is pro-étale cohomology](continuous-etale-cohomology-as-pro-etale-cohomology.md),
for $F_n = \mathbb{Z}/\ell^n\mathbb{Z}$ and $i = 1$, identifies
$H^1(X_{\text{proét}}, \hat{\mathbb{Z}}_\ell)$ with
$H^1_{\mathrm{cont}}(X_{\mathrm{et}}, (\mathbb{Z}/\ell^n\mathbb{Z})_n)$, the first cohomology of
$R\varprojlim_n R\Gamma(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$. For 2, the short exact
sequence of
[The cohomology of a derived limit of complexes](milnor-sequences-for-derived-limits.md),
for the inverse system $K_n = R\Gamma(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$ and $p = 1$,
gives the surjection onto $\varprojlim_n H^1(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$ with
kernel $R^1\varprojlim_n H^0(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z})$. By hypothesis the system
$H^0(X_{\mathrm{et}}, \mathbb{Z}/\ell^n\mathbb{Z}) = \mathbb{Z}/\ell^n\mathbb{Z}$ has the reductions
as transition maps, which are surjective, so its $R^1\varprojlim$ vanishes
([Mittag-Leffler inverse systems are acyclic for the limit](mittag-leffler-systems-are-acyclic-for-the-limit.md)).

The exact sequence used for 2 is also Jannsen's (3.1), which he states for the continuous étale
cohomology of any inverse system of abelian sheaves on the étale site of any scheme; with the
identification of 1 and the vanishing of that $R^1\varprojlim$, it gives 2.

## Depends on

- [Continuous Module Sheaf](../../not-yet-classified/continuous-adic-coefficients/continuous-module-sheaf.md),
  for the sheaf $\hat{\mathbb{Z}}_\ell$, the sheaf $U \mapsto C(U, M)$ on the small pro-étale site for
  $M = \mathbb{Z}_\ell$
- [Cohomology](../../not-yet-classified/pro-etale-cohomology-functoriality/cohomology.md), for the
  cohomology $H^1(X_{\text{proét}}, -)$ of a sheaf of modules on the small pro-étale site
- [Continuous étale cohomology is pro-étale cohomology](continuous-etale-cohomology-as-pro-etale-cohomology.md),
  for Jannsen's continuous étale cohomology
  $H^1_{\mathrm{cont}}(X_{\mathrm{et}}, (\mathbb{Z}/\ell^n\mathbb{Z})_n)$
- [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md), for
  $R\varprojlim$ and $R^1\varprojlim$
## Proof depends on

- [The ℓ-adic pro-étale sheaf is the limit of the constant sheaves](l-adic-pro-etale-sheaf-as-a-limit-of-constant-sheaves.md),
  for $\hat{\mathbb{Z}}_\ell = \varprojlim_n \nu^*(\mathbb{Z}/\ell^n\mathbb{Z})$
- [Continuous étale cohomology is pro-étale cohomology](continuous-etale-cohomology-as-pro-etale-cohomology.md),
  for the identification of 1
- [The cohomology of a derived limit of complexes](milnor-sequences-for-derived-limits.md),
  for the short exact sequence of 2
- [Mittag-Leffler inverse systems are acyclic for the limit](mittag-leffler-systems-are-acyclic-for-the-limit.md),
  for the vanishing of $R^1\varprojlim$ on a system with surjective transition maps

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>: Lemma 4.2.12, p. 30; Proposition 5.6.2 and its proof, p. 41; Lemma 6.8.2 (1) and its proof,
  pp. 58–59. Published in Astérisque 369 (2015), 99–201 (the published version not read; the page
  numbers above are those of the arXiv version).
- The Stacks Project, Tag 07KY (Lemma 15.88.10), <https://stacks.math.columbia.edu/tag/07KY>, and Tag
  07KW (Lemma 15.88.1), <https://stacks.math.columbia.edu/tag/07KW>.
- U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245: §3, the definition of
  continuous étale cohomology and the exact sequence (3.1), p. 216.

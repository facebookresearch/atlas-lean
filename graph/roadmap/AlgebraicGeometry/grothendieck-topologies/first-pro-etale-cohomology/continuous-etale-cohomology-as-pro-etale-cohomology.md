# Continuous étale cohomology is pro-étale cohomology

Let $X$ be a scheme and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the projection from the
pro-étale site. For an inverse system $(F_n)_{n \ge 1}$ of abelian sheaves on $X_{\mathrm{et}}$,
Jannsen's *continuous étale cohomology* $H^i_{\mathrm{cont}}(X_{\mathrm{et}}, (F_n))$ is the value at
$(F_n)$ of the $i$-th right derived functor of the functor
$(G_n) \mapsto H^0(X_{\mathrm{et}}, \varprojlim_n G_n)$ on inverse systems of abelian sheaves on
$X_{\mathrm{et}}$. It is the $i$-th cohomology of

$$R\Gamma_{\mathrm{cont}}(X_{\mathrm{et}}, (F_n)) = R\Gamma(X_{\mathrm{et}}, R\varprojlim_n F_n) \simeq R\varprojlim_n R\Gamma(X_{\mathrm{et}}, F_n).$$

If the transition maps $F_{n+1} \to F_n$ are surjective, there is a canonical isomorphism, for
every $i$,

$$H^i_{\mathrm{cont}}(X_{\mathrm{et}}, (F_n)) \cong H^i(X_{\text{proét}}, \varprojlim_n \nu^* F_n).$$

This is Bhatt and Scholze's Proposition 5.6.2, with their Definition 5.6.1 of continuous étale
cohomology, which they take from Jannsen.

## Depends on

- [Cohomology](../l-adic-cohomology/pro-etale-cohomology-functoriality/cohomology.md), for the
  cohomology $H^i(X_{\text{proét}}, -)$ of a sheaf of modules on the small pro-étale site
- [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md), for
  the derived limit $R\varprojlim_n R\Gamma(X_{\mathrm{et}}, F_n)$ in $D(\mathrm{Ab})$
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md),
  for $H^0(X_{\mathrm{et}}, -)$ and the derived global sections $R\Gamma(X_{\mathrm{et}}, F_n)$
- [The projection from the pro-étale site to the étale site](projection-from-the-pro-etale-to-the-etale-site.md), for $\nu$, $\nu^*$ and the small pro-étale site

## Proof depends on

- [One resolution for Jannsen continuous cohomology and term evaluation](one-resolution-for-jannsen-continuous-cohomology-and-term-evaluation.md), for the comparison of
  $H^i_{\mathrm{cont}}$ with the cohomology of $R\varprojlim_n R\Gamma(X_{\mathrm{et}}, F_n)$, and for
  the same commutation on $X_{\text{proét}}$
- [Étale cohomology is computed on the pro-étale site](etale-cohomology-on-the-pro-etale-site.md), for
  $R\Gamma(X_{\mathrm{et}}, F_n) \cong R\Gamma(X_{\text{proét}}, \nu^*F_n)$
- [The pro-étale topos of a scheme is replete](the-pro-etale-topos-is-replete.md)
- [Derived limits of surjective systems in a replete topos](derived-limits-in-a-replete-topos.md), for the system $(\nu^*F_n)$, whose transition maps are
  surjective because $\nu^*$ is exact

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, arXiv:1309.1198v2,
  <https://arxiv.org/abs/1309.1198v2>: Definition 3.1.1, p. 16; Proposition 3.1.10, p. 17;
  Proposition 3.2.3, p. 18; Proposition 4.2.8, p. 29; Corollary 5.1.6, p. 35; Definition 5.6.1 and
  Proposition 5.6.2 with its proof, p. 41. Published in Astérisque 369 (2015), 99–201 (the
  published version not read; the page numbers above are those of the arXiv version).
- U. Jannsen, *Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245: §3, the definition of
  $H^i(X, (F_n))$ as the $i$-th derived functor of $(F_n) \mapsto \varprojlim_n H^0(X, F_n)$ on
  inverse systems of sheaves on $X_{\mathrm{et}}$, p. 216, which Bhatt and Scholze cite on p. 41.

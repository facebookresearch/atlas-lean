# Étale cohomology is computed on the pro-étale site

Let $X$ be a scheme and $\nu \colon X_{\text{proét}} \to X_{\mathrm{et}}$ the
[projection](projection-from-the-pro-etale-to-the-etale-site.md) from its small pro-étale site to its small étale
site, with exact inverse image $\nu^*$ and right adjoint direct image $\nu_*$ on abelian sheaves. For every bounded below complex $K$ of abelian sheaves on $X_{\mathrm{et}}$, the unit map

$$K \to R\nu_*\nu^*K$$

is an isomorphism in $D^+(\mathrm{Ab}(X_{\mathrm{et}}))$. Consequently the pullback map

$$R\Gamma(X_{\mathrm{et}}, K) \to R\Gamma(X_{\text{proét}}, \nu^*K)$$

is an isomorphism. It is natural in $K$. For an inverse system $(F_n)_{n \ge 1}$ of abelian sheaves on
$X_{\mathrm{et}}$, the maps for the $F_n$ are the terms of one morphism, in the derived category
$D^+(\mathrm{Ab}(\mathbb{N}))$ of inverse systems of abelian groups, between the derived global sections of the
systems $(F_n)$ and $(\nu^*F_n)$, and this morphism is an isomorphism.

## Expansion

A good expansion first checks the first statement against the source below. It then states and links:

- the value of $\nu^*F$, for an abelian sheaf $F$ on $X_{\mathrm{et}}$, on an affine scheme
  $U = \varprojlim_i U_i$ that is a cofiltered limit of affine schemes $U_i$ étale over $X$, namely
  $\varinjlim_i F(U_i)$, and the same formula
  $H^p(U, \nu^*F) = \varinjlim_i H^p(U_i, F)$ for the cohomology groups;
- the construction of the morphism for a whole inverse system, which does not follow from the maps for the
  single terms;
- that such affine schemes $U$ form a basis of $X_{\text{proét}}$;
- the reduction from a bounded below complex to a single sheaf by the hypercohomology spectral
  sequence.

## Depends on

- [The projection from the pro-étale site to the étale site](projection-from-the-pro-etale-to-the-etale-site.md)
- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md),
  for the derived global sections of an abelian sheaf

## Sources

- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015), 99–201,
  arXiv:1309.1198v2, <https://arxiv.org/abs/1309.1198v2>, Corollary 5.1.6, p. 35 of the arXiv
  version, for the statement on bounded below complexes (not read; unverified).
- The last statement, on inverse systems, is derived here from the first one.

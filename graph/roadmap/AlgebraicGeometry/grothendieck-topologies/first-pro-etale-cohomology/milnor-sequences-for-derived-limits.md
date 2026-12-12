# The cohomology of a derived limit of complexes

Let $K = (K_n^\bullet)_{n \ge 1}$ be an object of $D(\mathrm{Ab}(\mathbb{N}))$, an inverse system of
complexes of abelian groups, and $R\varprojlim K$ its
[derived limit](derived-limit-on-the-unbounded-derived-category.md). There is a canonical distinguished triangle

$$R\varprojlim K \to \prod_n K_n^\bullet \to \prod_n K_n^\bullet \to R\varprojlim K[1]$$

in $D(\mathrm{Ab})$, and its long exact cohomology sequence breaks up into short exact sequences,
one for each integer $p$:

$$0 \to R^1\varprojlim_n H^{p-1}(K_n^\bullet) \to H^p(R\varprojlim K) \to \varprojlim_n H^p(K_n^\bullet) \to 0.$$

These are the Stacks Project's Lemmas 15.88.9 and 15.88.10.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the replacement of $K$ by a quasi-isomorphic system whose terms are acyclic for $\varprojlim$
  ([The derived limit on the unbounded derived category](derived-limit-on-the-unbounded-derived-category.md),
  the Stacks Project's Lemma 15.88.1, items (4) and (5)), for which the triangle is the termwise
  short exact sequence $0 \to \varprojlim_n K_n^p \to \prod_n K_n^p \to \prod_n K_n^p \to 0$, and the
  exactness of products of abelian groups (the proof of Lemma 15.88.9);
- the identification of the kernel and the cokernel of the middle map on cohomology,
  $\prod_n H^p(K_n^\bullet) \to \prod_n H^p(K_n^\bullet)$, with $\varprojlim_n H^p(K_n^\bullet)$ and
  $R^1\varprojlim_n H^p(K_n^\bullet)$ (the proof of Lemma 15.88.10).

## Depends on

- [The derived limit on the unbounded derived category](derived-limit-on-the-unbounded-derived-category.md),
  for $R\varprojlim$ on $D(\mathrm{Ab}(\mathbb{N}))$
- [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md),
  for $R^1\varprojlim$

## Sources

- The Stacks Project, Tag 07KX (Lemma 15.88.9) and its proof,
  <https://stacks.math.columbia.edu/tag/07KX>, and Tag 07KY (Lemma 15.88.10) and its proof,
  <https://stacks.math.columbia.edu/tag/07KY>.

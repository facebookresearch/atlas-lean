# Model functions are dense among continuous functions on a Berkovich analytification

Fix a number field $K$, a projective $K$-variety $X$ and a non-archimedean place $v$ of $K$; let $K_v$ be the completion, $\mathcal O_{K_v}$ its valuation ring, $\varpi$ a uniformizer, and $X_v^{\mathrm{an}}$ the [Berkovich analytification](../../../nonarchimedean-geometry/affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-analytification-of-schemes.md) of $X_{K_v}$. Let $\mathcal O$ be the trivial line bundle on $X_v^{\mathrm{an}}$. A [formal model](../../../nonarchimedean-geometry/formal-models-and-semistable-skeletons/skeletons-and-semistable-models/admissible-formal-model-and-generic-fiber.md) $\mathfrak X$ of $X_v^{\mathrm{an}}$ over $\mathcal O_{K_v}$, with a line bundle $\mathfrak M$ on $\mathfrak X$ whose generic fibre is $\mathcal O$, defines a metric $\lVert \cdot \rVert$ on $\mathcal O$: for every formal open subscheme $\mathfrak U$ of $\mathfrak X$, with generic fibre $U$, and every trivialization $\sigma$ of $\mathfrak M$ over $\mathfrak U$, one has $\lVert \sigma \rVert(x) = 1$ for all $x \in U$. Metrics on $\mathcal O$ of this form are *formal*, and a *model function* on $X_v^{\mathrm{an}}$ is a function $-\frac1l \log \lVert 1 \rVert$ for a nonzero integer $l$ and a formal metric $\lVert \cdot \rVert$ on $\mathcal O$.

**Theorem (Gubler).** The model functions on $X_v^{\mathrm{an}}$ make up a vector space over $\mathbb Q$, and this space is dense in the space of real continuous functions on $X_v^{\mathrm{an}}$ for the supremum norm.

## Expansion

A good expansion adds and links the pages that a proof of the theorem needs. Yuan states the density without a proof and credits it to Theorem 7.12 of Gubler's paper, which was not read here; he also states without a proof that the model functions make up a vector space (p. 40).

## Depends on

- [Berkovich analytification of a scheme of locally finite type](../../../nonarchimedean-geometry/affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Admissible formal model and Raynaud generic fiber](../../../nonarchimedean-geometry/formal-models-and-semistable-skeletons/skeletons-and-semistable-models/admissible-formal-model-and-generic-fiber.md)

## Proof depends on

Dependencies not recorded.

## Remarks

The source's claims beyond the statement above. On every line bundle $L$ over the analytification, the metrics given by a formal model of $(X_v^{\mathrm{an}}, L^e)$ for some integer $e \ge 1$, through $e$-th roots as Chambert-Loir defines them, are dense among the continuous metrics; Chambert-Loir derives this from Gubler's Theorem 7.12 (§2.1, p. 4).

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae 173 (2008), no. 3, 603–649, [doi:10.1007/s00222-008-0127-9](https://doi.org/10.1007/s00222-008-0127-9) (not read; unverified); read in [arXiv:math/0612424v2](https://arxiv.org/abs/math/0612424v2), whose numbering and pages are used: §3.3, Definition 3.4 and the density theorem after it, in the case $B = X_v^{\mathrm{an}}$, which Yuan credits to Gubler (p. 40).
- Antoine Chambert-Loir, *Mesures et équidistribution sur les espaces de Berkovich*, Journal für die reine und angewandte Mathematik 595 (2006), 215–235, [doi:10.1515/CRELLE.2006.049](https://doi.org/10.1515/CRELLE.2006.049) (not read; unverified); read in [arXiv:math/0304023v3](https://arxiv.org/abs/math/0304023v3), whose numbering and pages are used: §2.1, with the definition of formal metrics (p. 4).
- W. Gubler, *Local heights of subvarieties over non-archimedean fields*, Journal für die reine und angewandte Mathematik 498 (1998), 61–113, Theorem 7.12 (not read; unverified), to which Yuan attributes the density theorem (p. 40).

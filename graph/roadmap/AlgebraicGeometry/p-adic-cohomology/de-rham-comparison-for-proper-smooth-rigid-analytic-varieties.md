# De Rham comparison for proper smooth rigid-analytic varieties

Let $k$ be a discretely valued complete nonarchimedean extension of $\mathbb{Q}_p$ with perfect residue field, $\bar k$ an algebraic closure
of $k$ and $\hat{\bar k}$ its completion, and let $X$ be a proper smooth rigid-analytic variety over $k$. Then:

1. the Hodge–de Rham spectral sequence $H^i(X, \Omega^j_X) \Rightarrow H^{i+j}_{\mathrm{dR}}(X)$ degenerates;
2. there is a Hodge–Tate decomposition, for every $i \ge 0$,

    $$H^i(X_{\bar k, \mathrm{et}}, \mathbb{Q}_p) \otimes_{\mathbb{Q}_p} \hat{\bar k} \cong \bigoplus_{j=0}^{i} H^{i-j}(X, \Omega^j_X) \otimes_k \hat{\bar k}(-j);$$

3. the $p$-adic étale cohomology $H^i(X_{\bar k, \mathrm{et}}, \mathbb{Q}_p)$ is a de Rham representation of $\operatorname{Gal}(\bar k/k)$, with
   associated filtered $k$-vector space $H^i_{\mathrm{dR}}(X)$ with its Hodge filtration.

Here $\hat{\bar k}(-j)$ is the Tate twist of $\hat{\bar k}$ by the $(-j)$-th power of the cyclotomic character, and the filtered $k$-vector
space associated with a de Rham representation $V$ is $D_{\mathrm{dR}}(V) = (B_{\mathrm{dR}} \otimes_{\mathbb{Q}_p} V)^{\operatorname{Gal}(\bar k/k)}$ with
$\operatorname{Fil}^i D_{\mathrm{dR}}(V) = (\operatorname{Fil}^i B_{\mathrm{dR}} \otimes_{\mathbb{Q}_p} V)^{\operatorname{Gal}(\bar k/k)}$, for Fontaine's field of
$p$-adic periods $B_{\mathrm{dR}}$ of $\hat{\bar k}$. The de Rham cohomology, its Hodge filtration and the groups $H^{i-j}(X, \Omega^j_X)$ are
those of the de Rham complex of $X$ along its structure map to $\operatorname{Spa}(k, \mathcal{O}_k)$.

## Expansion

This node is still to be broken down. Scholze deduces it from his Theorem 1.6 (Theorem 8.4) for the lisse sheaf $\mathbb{Z}_p$. A good
expansion follows that proof and states and links:

- the pro-étale site $X_{\text{proét}}$ (§3), with the covers of Definitions 3.3, 3.4 and 3.9 restricted as in the corrigendum, (1)
  ([Transfinite Cover Presentation](../not-yet-classified/analytic-pro-object-sites/transfinite-cover-presentation.md),
  [Bms Topology](../not-yet-classified/analytic-pro-object-sites/bms-topology.md),
  [Pro Etale Presentation](../not-yet-classified/analytic-pro-object-sites/pro-etale-presentation.md),
  [Point Realization](../not-yet-classified/analytic-pro-object-sites/point-realization.md));
- lisse $\hat{\mathbb{Z}}_p$-sheaves (Definition 8.1, [Is Lisse](../not-yet-classified/pro-etale-integral-lisse-modules/is-lisse.md)) and Proposition 8.2,
  whose last clause is
  [Pro-étale derived limit of a lisse tower is concentrated in degree 0](../not-yet-classified/pro-etale-integral-towers/derived-integral-realization-concentrate.md);
- the primitive comparison theorem (Theorem 5.1, p. 38; Theorem 1.3, p. 4);
- the period sheaves $\mathbb{A}_{\inf}$, $\mathbb{B}_{\inf}$, $\mathbb{B}^+_{\mathrm{dR}}$, $\mathbb{B}_{\mathrm{dR}}$ (Definition 6.1, p. 48; Lemma 6.3;
  Theorem 6.5; Proposition 6.7), sheaf versions of the rings of
  [Fontaine's map θ and its surjectivity](../../NumberTheory/algebraic-number-theory/galois-representations/p-adic-hodge-theory/period-rings/ring-r-and-b-dr/fontaine-s-map-theta.md);
- the structural sheaves $\mathcal{O}\mathbb{B}^+_{\mathrm{dR}}$ and $\mathcal{O}\mathbb{B}_{\mathrm{dR}}$ in the corrected definition of the corrigendum,
  (3), with the strengthened form of Proposition 6.10 given there; the Poincaré lemma (Corollary 6.13, p. 54), Proposition 6.16 (pp. 54–55)
  and Corollary 6.19;
- filtered $\mathcal{O}_X$-modules with integrable connection and the $\mathbb{B}^+_{\mathrm{dR}}$-local systems associated with them (Definitions
  7.1, 7.4, 7.5, Theorems 7.2 and 7.6, pp. 57–60; Definition 8.3, p. 67);
- Theorem 7.11 with Lemma 7.13 (pp. 64–66);
- Theorem 8.4 (p. 67, proof pp. 67–68), whose first isomorphism is, for the identity of $X$ over the base, the map of
  [Comparison](../not-yet-classified/relative-integral-period-comparison/comparison.md).

## Depends on

- [Analytic Adic Space](../not-yet-classified/analytic-tate-adic-models/analytic-adic-space.md), for rigid-analytic varieties over $k$ as analytic adic spaces
- [Base Realization](../not-yet-classified/analytic-proper-smooth-sources/base-realization.md), for $\operatorname{Spa}(k, \mathcal{O}_k)$
- [Smooth Chart](../not-yet-classified/analytic-proper-smooth-sources/smooth-chart.md), for smoothness over $\operatorname{Spa}(k, \mathcal{O}_k)$
- [Is Proper](../not-yet-classified/analytic-proper-smooth-sources/is-proper.md), for properness
- [Is Topologically Finite Type](../not-yet-classified/analytic-proper-smooth-sources/is-topologically-finite-type.md), for the finiteness in properness
- [Absolute Forms](../not-yet-classified/analytic-perfectoid-period-charts/absolute-forms.md), for $\Omega^1_X$ and its exterior powers
- [Term](../../CategoryTheory/not-yet-classified/native-filtered-de-rham-outputs/term.md) and [Graded](../../CategoryTheory/not-yet-classified/native-filtered-de-rham-outputs/graded.md), for the de Rham complex and its graded pieces
- [Higher De Rham](../../CategoryTheory/not-yet-classified/native-filtered-de-rham-outputs/higher-de-rham.md), [Higher Filtration](../../CategoryTheory/not-yet-classified/native-filtered-de-rham-outputs/higher-filtration.md) and [Higher Hodge](../../CategoryTheory/not-yet-classified/native-filtered-de-rham-outputs/higher-hodge.md), for $H^i_{\mathrm{dR}}(X)$, its Hodge filtration and $H^{i-j}(X, \Omega^j_X)$
- [Graded Boundary](../../CategoryTheory/not-yet-classified/native-filtered-de-rham-outputs/graded-boundary.md), for the degeneration of the Hodge–de Rham spectral sequence
- [de Rham representations](../../NumberTheory/algebraic-number-theory/galois-representations/p-adic-hodge-theory/de-rham-representations.md), for de Rham representations and $D_{\mathrm{dR}}(V)$
- [Cyclotomic character and Tate twists](../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character-and-tate-twists.md), for $\hat{\bar k}(-j)$

## Proof depends on

- [The ring B_dR^+ is a complete discrete valuation ring with residue field C](../../NumberTheory/algebraic-number-theory/galois-representations/p-adic-hodge-theory/period-rings/ring-r-and-b-dr/b-dr-plus.md), for Fontaine's field $B_{\mathrm{dR}}$ of $\hat{\bar k}$ (Theorem 7.11) and the values of the period sheaves on affinoid perfectoid objects (Theorem 6.5)
- [The element t = log[ε] of B_dR^+](../../NumberTheory/algebraic-number-theory/galois-representations/p-adic-hodge-theory/period-rings/ring-r-and-b-dr/the-element-t.md), for the generator $t$ of $\operatorname{Fil}^1$ (Definition 6.1 (iii), Proposition 6.7)
- [Absolute Positive Filtration](../../CategoryTheory/not-yet-classified/structural-de-rham-period-sources/absolute-positive-filtration.md) and [Absolute Full](../../CategoryTheory/not-yet-classified/structural-de-rham-period-sources/absolute-full.md), for $\operatorname{Fil}^i \mathbb{B}^+_{\mathrm{dR}}$ and $\mathbb{B}_{\mathrm{dR}}$ (Definition 6.1)

## Sources

- P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, Forum Math. Pi 1 (2013), e1, <https://doi.org/10.1017/fmp.2013.1>
  (arXiv:1205.3463v2, same numbering): Corollary 1.8, pp. 5–6 ("For any proper smooth rigid-analytic variety X over k, the Hodge–de Rham
  spectral sequence … degenerates, there is a Hodge–Tate decomposition … and the p-adic étale cohomology $H^i(X_{\bar k,\mathrm{ét}}, \mathbb{Q}_p)$ is
  de Rham, with associated filtered k-vector space $H^i_{\mathrm{dR}}(X)$."); Theorem 1.6 and Remark 1.7, p. 5 (k: "a discretely valued complete
  nonarchimedean extension of Qp with perfect residue field κ, and algebraic closure k̄"; "We define the Hodge cohomology as the hypercohomology
  of the associated graded of the de Rham complex of E, with the filtration induced from Fil•."); Remark 7.12, p. 65 ("If E = O_X with trivial
  filtration and connection, then $\operatorname{gr}^j(\mathrm{DR}(E)) = \Omega^j_X[-j]$, and hence $H^{i-j,j}_{\mathrm{Hodge}}(X, E) = H^{i-j}(X, \Omega^j_X)$.");
  Theorem 8.4, p. 67, with its proof, pp. 67–68.
- P. Scholze, *p-adic Hodge theory for rigid-analytic varieties – corrigendum*, Forum Math. Pi 4 (2016), e6,
  <https://doi.org/10.1017/fmp.2016.4>: (1) and (3), pp. 1–3 ("the results of the paper are not affected").

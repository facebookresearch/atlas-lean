# Pointed presheaves classify filtered-colimit functors on stable categories

Let $\mathcal C=(\mathrm{Cat}^{\mathrm{perf}}_\infty)^\omega$ be the essentially small full subcategory of compact objects in the $\infty$-category of small idempotent-complete stable $\infty$-categories and exact functors. Let $\mathcal D$ be a pointed presentable $\infty$-category, and let $\operatorname{Pre}(\mathcal C)_*=\operatorname{Fun}(\mathcal C^{\mathrm{op}},\mathcal S_*)$ be the $\infty$-category of presheaves of pointed spaces. Restriction to the pointed representables $y(c)_+$, followed by filtered-colimit extension from $\mathcal C$, induces an equivalence

$$
\operatorname{Fun}^{L}(\operatorname{Pre}(\mathcal C)_*,\mathcal D)\simeq \operatorname{Fun}_{\mathrm{flt}}(\mathrm{Cat}^{\mathrm{perf}}_\infty,\mathcal D),
$$

where the two sides consist of functors preserving all small colimits and filtered colimits, respectively. Here $y(c)$ is the representable presheaf of spaces and $+$ adjoins a disjoint basepoint.

## Proof sketch

Free presheaf cocompletion identifies colimit-preserving functors on unpointed presheaves with functors on $\mathcal C$. Adjoining a basepoint gives the same universal property for pointed presheaves with target $\mathcal D$: the pointed completion is universal for colimit-preserving functors to pointed presentable categories. Thus the first equivalence is restriction along $c\mapsto y(c)_+$. The canonical Ind extension from $\mathcal C$ to $\mathrm{Cat}^{\mathrm{perf}}_\infty\simeq\operatorname{Ind}(\mathcal C)$ gives the second equivalence; its inverse restricts a filtered-colimit-preserving functor to $\mathcal C$.

## Depends on

- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)
- [Stable Infinity Category](../../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [Exact functors between stable ∞-categories](../../../stable-infinity-categories/exact-functor-characterization.md)
- [Kappa-compact object in an infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [Pointed objects of an infinity-category](../../../stable-infinity-categories/pointed-completion.md)

## Proof depends on

- [Small stable categories form compactly generated infinity-categories](../../stable-categorical-k-theory/categorical-k-invariants/small-stable-category-compact-generation.md)
- [Presheaves are the free small-colimit completion](../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-free-cocompletion.md)
- [The colimit universal property of pointed completion](../../../stable-infinity-categories/pointed-completion-universal-property.md)
- [The filtered Ind universal property](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-universal-property.md)

## Sources

- A. J. Blumberg, D. Gepner, and G. Tabuada, *A universal characterization of higher algebraic K-theory*, Geometry & Topology 17 (2013), pp. 733–838, DOI 10.2140/gt.2013.17.733 — [source edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), Lemma 6.4 and its proof, p. 786, and Corollary 4.25.

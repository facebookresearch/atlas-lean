# The sphere is compact in the chosen spectrum localization

Fix a universe $U$, and write $\mathrm{Sp}_U$ for the stable localization of
$U$-small simplicial symmetric spectra. For every $U$-small filtered
infinity-category $J$ and diagram $D:J\to\mathrm{Sp}_U$, the natural map

$$
\operatorname*{colim}_{j\in J}\operatorname{Map}_{\mathrm{Sp}_U}(\mathbb S,D_j)
\longrightarrow
\operatorname{Map}_{\mathrm{Sp}_U}\left(\mathbb S,\operatorname*{colim}_{j\in J}D_j\right)
$$

is an equivalence of spaces. In particular the sphere $\mathbb S$ is $\omega$-compact.

## Proof sketch

Apply the finite-subdiagram construction in HTT 5.3.1.16 to the indexing
infinity-category. Its cofinal ordinary filtered poset is direct: rank a
finite simplicial subdiagram by its number of nondegenerate simplices.
Rectify the reindexed diagram by full diagram localization, then replace
its values functorially by stable fibrant symmetric spectra. Ordinary
filtered colimit computes the derived spectrum colimit on this direct
poset and preserves stable fibrancy. The enriched free-spectrum calculation
identifies the mapping space from the sphere with level zero, naturally
on the fibrant diagram and on its colimit. At level zero the comparison is
the filtered Kan colimit comparison. Cofinality transports this same map
back to the original index. No ordinary finite-presentability assertion
about the underlying spectrum alone would establish this conclusion.

## Depends on

- [The category of spectra](../../spectra.md)
- [Sphere spectrum](../../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)
- [Kappa-compact object in an infinity-category](../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)

## Proof depends on

- [A cofinal filtered-poset model](../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/filtered-poset-cofinal-model.md)
- [Cofinal reindexing preserves infinity-categorical colimits](../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)
- [Full diagram localization of a complete model category](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/model-category-full-diagram-localization.md)
- [Ordinary filtered symmetric-spectrum colimits are derived](ordinary-filtered-symmetric-spectrum-colimit-is-derived.md)
- [Filtered colimits of simplicial Omega-spectra](filtered-colimits-of-simplicial-omega-spectra.md)
- [Derived sphere maps are the fibrant level-zero space](derived-sphere-maps-are-fibrant-level-zero.md)
- [Filtered Kan colimits and loops](filtered-kan-colimit-and-loop-comparison.md)

## Expansion

Construct the filtered reindexing and the natural mapping-space comparison.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, PUP (2009), corrected author edition 2 August 2012 — [published source](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.1.16 and full finite-subdiagram construction, pp 382–383.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 5.1.3/Corollary 5.1.6.
- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Lemma 3.4.5, Corollary 3.4.13, Lemma 4.2.14 finite-source argument.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.9.8 and Proposition 7.10.13.

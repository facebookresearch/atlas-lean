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

Derived realization and orthogonal prolongation compare the stable
symmetric-spectrum localization to the orthogonal one and hence to the
usual infinity-category of spectra. The comparison preserves the derived
smash and carries the symmetric sphere unit to the sphere of spectrum
objects.
The latter is the suspension spectrum of the one-point unbased
space, or equivalently of the pointed $S^0$. In the proof of
Proposition 1.4.3.7, the right adjoint $\Omega^\infty$ preserves
filtered colimits, so its left adjoint $\Sigma^\infty_+$ takes
compact spaces to compact spectra. Apply this to the point. The
equivalence of models preserves mapping spaces and colimits and
carries the stated comparison map to this same compactness map.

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

Identify the sphere across the stable symmetric-spectrum comparison
and transport the natural map. A direct calculation in symmetric
spectra uses cofinal filtered reindexing, diagram rectification,
the filtered-colimit comparison on stably fibrant objects, and
the identification of maps from the sphere with level zero.

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, PUP (2009), corrected author edition 2 August 2012 — [published source](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.1.16 and full finite-subdiagram construction, pp 382–383.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 5.1.3/Corollary 5.1.6.
- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Example 1.2.4 and Corollary 2.2.4 for the sphere unit; Lemma 3.4.5, Corollary 3.4.13, Lemma 4.2.14 finite-source argument.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.9.8 and Proposition 7.10.13.

- Jacob Lurie, *Higher Algebra*, September 2017 — [checked edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), §1.4.3, especially the proof of Proposition 1.4.3.7, for the compactness of suspension spectra of compact spaces; the sphere definition before Corollary 1.4.4.6.
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, [*Model categories of diagram spectra*](https://doi.org/10.1112/S0024611501012692), *Proc. London Math. Soc.* (3) **82** (2001), 441–512, §19, Theorem 19.3 for realization, Example 4.4, Proposition 3.3 and Theorem 10.4 for orthogonal prolongation, and Proposition 3.2 and Lemma 10.3 for the sphere.
- T. Nikolaus and P. Scholze, [*On topological cyclic homology*](https://doi.org/10.1007/s11511-018-0167-8), *Acta Math.* **221** (2018), 203–409, §II.2 after Definition II.2.1 for the usual category of spectra and its smash unit, and Proposition A.5 and Theorem A.7(6) for the symmetric monoidal localization on cofibrant objects.

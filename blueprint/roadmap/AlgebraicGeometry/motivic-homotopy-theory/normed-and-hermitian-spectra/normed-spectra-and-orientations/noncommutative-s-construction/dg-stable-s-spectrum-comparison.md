# The DG and stable-category S spectra agree

For a commutative ring R and a locally cofibrant R-linear DG category T, let Perf(T) be its small stable idempotent-complete derived category and let K^c_dg(T) be the Waldhausen spectrum of perfect cofibrant T-modules. There is a natural equivalence K^c_dg(T)≃K(Perf(T)), with every iterated S level identified through the ordinal/cofiber-diagram model and with compatible one-skeleton spectrum maps.

## Proof sketch

The source comparison identifies the weak-equivalence nerve of the DG S model with the core of the gap/flag model. Iterate its derived Hom/ordinal comparison and use the original interval-arrow projection for each circle insertion. The full homotopical Waldhausen/S-model comparison supplies the equivalence of spectra, not just its zeroth infinite-loop-space formula.

## Depends on

- [Morita-normalized connective K-theory](../../../../../CategoryTheory/higher-categories/algebraic-k-theory/stable-categorical-k-theory/categorical-k-invariants/morita-normalized-connective-k-theory.md)
- [The Waldhausen K-theory spectrum](../../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/waldhausen-k-theory-spectrum.md)
- [Iterated S diagrams are tensor products of ordinal representables](iterated-s-tensor-representability.md)

## Expansion

- Expand the perfect-cofibrant module model over arbitrary commutative R, its derived Hom and compact/Morita comparisons, and the strict/homotopical S comparison in all iterated directions. A field-only DG model is not a proxy for this ring scope.
- Compare the DG and stable-category S spectra, including their actual circle-insertion maps. The full Waldhausen gluing and independent additivity/positive-Omega comparisons remain separate support packages.

## Proof depends on

- [The projective DG-module model structure](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/projective-dg-module-models/projective-dg-module-model.md)
- [Functorial cofibrant DG-module augmentations](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/projective-dg-module-models/functorial-cofibrant-dg-module-replacement.md)
- [Cofibrant DG Hom preserves target quasi-isomorphisms](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/projective-dg-module-models/cofibrant-dg-hom-quasi-isomorphisms.md)
- [The cofibrant DG enhancement recovers the derived category](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/projective-dg-module-models/cofibrant-dg-h-zero-derived-comparison.md)

- [The unpointed DG-category model structure](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/dg-category-models/tabuada-dg-category-model.md)
- [Construction of functorial augmented DG frame systems](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/dg-category-models/dg-frame-system-construction.md)
- [DG frames compute the model mapping function complex](../../../../../CategoryTheory/enriched-categories/dg-noncommutative-geometry/dg-category-models/dg-frame-mapping-function-complex.md)

## Sources

- Marco Robalo, K-theory and the bridge from motives to noncommutative motives, Advances in Mathematics 269 (2015), 399–550, DOI 10.1016/j.aim.2014.10.011 — [source edition](https://doi.org/10.1016/j.aim.2014.10.011), Construction4.14, pp499–500, weak-equivalence pairs and equation(4.18); Remark4.44, pp538–539, simplicial representability.
- Andrew Blumberg, David Gepner and Gonçalo Tabuada, A universal characterization of higher algebraic K-theory, Geometry & Topology 17 (2013), 733–838, DOI 10.2140/gt.2013.17.733 — [source edition](https://msp.org/gt/2013/17-2/gt-v17-n2-p03-s.pdf), §7.2, printedpp792–794, full model/rigidification comparison; Theorem7.8 and Corollary7.9.

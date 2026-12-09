# Homotopy Theory

## Mathematical overview

Model categories organize homotopy theory around weak equivalences,
cofibrations, and fibrations. This guide focuses on tools that work in
model categories, not just in spaces: lifting and factorization, cylinders
and path objects, replacements, homotopy categories, and derived
constructions. For the general categorical construction of formally
inverting maps, see [Localization of categories](../../CategoryTheory/localization-of-categories/README.md).

### Reading order

Start with [the development of model categories](model-category-development/README.md),
which opens with a foundations page. Read the
[Quillen adjunction and Brown preservation entries](#model-categories-and-quillen-functors)
before [Quillen equivalences](quillen-equivalences-and-their-recognition/README.md).
For the ordinary categorical background, see [Adjunctions and Kan extensions](../../CategoryTheory/adjunctions-and-kan-extensions/README.md).

Next, browse [factorizations and model generation](#factorizations-and-model-generation)
for how model structures and their chosen factorizations are built. Turn to
[replacement functors and derived adjunctions](#replacement-functors-and-derived-adjunctions)
for cofibrant and fibrant replacements, comparisons between choices, and
how the resulting adjunction is expressed on representatives.

From there, choose a branch. In [Reedy diagrams and frames](#reedy-diagrams-and-frames),
start with the direct and inverse maps in the simplex Reedy structure,
then read the latching and matching constructions, model structures, and frames. For tensor products, start with the
[monoidal model axioms](#monoidal-model-axioms), which separate the
pushout-product and unit conditions, then read
[derived tensor and enrichment](#derived-tensor-and-enrichment) for the
passage to the homotopy category and the coherence of its tensor. The
underlying categorical notions are in [Monoidal categories](../../CategoryTheory/monoidal-categories/README.md)
and [Enriched categories](../../CategoryTheory/enriched-categories/README.md).
This is a suggested reading order, not a list of formal dependencies.

For models of spaces, start instead with
[simplicial sets and Kan complexes](simplicial-methods/README.md). For paths,
homotopies of spaces, CW complexes, and invariants such as
[singular homology](../algebraic-topology/homology-cohomology/singular-homology/README.md),
see [Algebraic Topology](../algebraic-topology/README.md). For stable
applications, turn to [spectra](../algebraic-topology/stable-homotopy-theory/README.md)
and then [chromatic homotopy](../algebraic-topology/chromatic-homotopy-theory/README.md)
for periodic phenomena. The Waldhausen entries below are a separate route
through cofibration sequences and the S-construction. The Thomason and
Grothendieck entries concern specific higher-category models, not general
model-category foundations or a guide to higher categories as a whole; for
that broader route, see [Bicategories and higher categories](../../CategoryTheory/higher-categories/README.md).

### Sources

Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), AMS, 1999.
Start with Chapter 1 for model categories, homotopy categories, and Quillen
functors; use Chapter 4 for monoidal model categories.

Philip S. Hirschhorn, [*Model Categories and Their Localizations*](https://doi.org/10.1090/surv/099),
AMS, 2003. Use it for cofibrant generation and cellular methods, Reedy model
structures and framings, and Bousfield localization.

Paul G. Goerss and John F. Jardine, [*Simplicial Homotopy Theory*](https://link.springer.com/book/10.1007/978-3-0346-0189-4),
Birkhäuser, 1999. Chapter I introduces simplicial sets, realization, and
Kan complexes; Chapter II treats the homotopy theory of model categories.

## Contents

### Model categories and Quillen functors

- [Development of model categories](model-category-development/README.md)
- [Quillen adjunctions and Quillen functors](quillen-adjunctions-and-quillen-functors/README.md)
- [Contravariant Brown preservation on cofibrant objects](source-functor-weak-of-trivial-cofibrati.md)
- [Brown's lemma for covariant functors on cofibrant objects](brown-s-lemma-for-covariant-functors-on-cofibran/README.md)
- [Brown preservation on fibrant objects](target-functor-weak-of-trivial-fibration.md)
- [Quillen equivalences and their recognition](quillen-equivalences-and-their-recognition/README.md)
- [Cofibrations under changes of model structure](cofibrations-under-changes-of-model-structure/README.md)
- [Identity comparisons between explicit model structures](identity-comparisons-between-two-explicit-model/README.md)

### Factorizations and model generation

- [Functorial factorization and model generation](functorial-factorization-and-model-generation/README.md)
- [Cofibrant generation from uniform relative smallness](exists-cofibrant-generation-data-of-unif.md)
- [Model-category recognition](model-category-recognition/README.md)
- [Model construction from two generating families and given factorizations](a-model-constructed-from-the-original-two-famili/README.md)
- [Two-family model construction at a supplied regular cardinal and bottom stage](original-two-family-assembly-at-a-supplied-regul/README.md)
- [Properness prerequisites for the two generating weak factorization systems](properness-prerequisites-from-the-actual-i-k-wea/README.md)
- [Transport of chosen factorizations to a model carrier](transport-the-actual-chosen-factorization-throug/README.md)

### Replacement functors and derived adjunctions

- [Cofibrant and fibrant replacement data](cofibrant-and-fibrant-replacement-data/README.md)
- [Replacement data from cofibrant generation](replacement-data-from-cofibrant-generation/README.md)
- [Replacements from a given complete factorization](replacements-obtained-from-a-given-complete-fact/README.md)
- [Functorial replacement and cellular approximation](functorial-replacement-and-cellular-approximatio/README.md)
- [Weak comparison maps between replacement functors](weak-comparison-maps-between-replacement-functor/README.md)
- [Derived adjunction from separate cofibrant and fibrant replacements](the-derived-adjunction-of-the-original-separate/README.md)
- [Coherence of the two replacement paths](coherence-of-the-two-original-replacement-paths/README.md)
- [Representatives for the derived adjunction's Hom equivalence](original-representatives-of-the-chosen-derived-h/README.md)

### Reedy diagrams and frames

- [Simplicial and cosimplicial Reedy boundaries](simplicial-and-cosimplicial-reedy-boundaries/README.md)
- [Reedy model structures and factorizations](reedy-model-structures-and-factorizations/README.md)
- [Free and cofree endpoints for replacement frames](free-and-cofree-endpoints-for-replacement-frames/README.md)
- [Reedy boundaries of replacement-frame endpoints](reedy-boundaries-of-replacement-frame-endpoints/README.md)
- [Functorial frames on cofibrant and fibrant replacements](functorial-frames-on-cofibrant-and-fibrant-repla/README.md)

### Monoidal model axioms

- [Axioms for closed symmetric monoidal model categories](closed-symmetric-monoidal-model-source-axioms/README.md)
- [The pushout-product axiom](the-pushout-product-part-of-the-monoidal-model-a/README.md)
- [Right tensoring a trivial cofibration by a cofibrant object](whisker-right-trivial-cofibration-weak-o.md)
- [Cofibrant tensor products and finite tensor powers](cofibrant-tensor-products-and-finite-tensor-powe/README.md)
- [Tensor–internal Hom Quillen adjunctions](tensor-quillen-adjunctions-from-pushout-products/README.md)
- [Brown invariance for tensor and internal Hom before the unit axiom](brown-invariance-before-the-unit-axiom/README.md)
- [A unit witness from a cofibrant approximant, without closedness](a-unit-witness-from-a-cofibrant-approximant-with/README.md)
- [The unit axiom for a supplied replacement of a cofibrant unit](unit-axioms-for-a-supplied-replacement-of-a-cofi/README.md)
- [Comparing a unit-axiom witness with a supplied replacement](comparing-an-established-unit-witness-with-a-sup/README.md)

### Derived tensor and enrichment

- [Tensor criteria for a derived monoidal structure](tensor-criteria-for-a-derived-monoidal-structure/README.md)
- [Tensor on the homotopy category](tensor-on-the-homotopy-category/README.md)
- [Associator of the derived tensor](associator-of-the-derived-tensor/README.md)
- [Unitors of the derived tensor](unitors-of-the-derived-tensor/README.md)
- [Equality of natural transformations from cofibrant representatives](equality-of-natural-transformations-from-cofibra/README.md)
- [Computing the derived associator and unitors](computation-of-the-derived-associator-and-unitor/README.md)
- [Monoidal structure on the homotopy category](monoidal-structure-on-the-homotopy-category/README.md)
- [Derived enriched Hom](derived-enriched-hom/README.md)

### Simplicial models of spaces

- [Simplicial Methods](simplicial-methods/README.md)

### Waldhausen constructions

- [Waldhausen categories and cofibration sequences](waldhausen-categories-and-cofibration-sequences/README.md)
- [Finite stages of the Waldhausen S-construction](finite-stages-of-the-waldhausen-s-construction/README.md)

### Higher-category models

- [Thomason model structures on strict higher categories in positive finite dimensions and dimension omega](strict-higher-thomason-model-structures.md)
- [Elementary expansions of cellular models of a Grothendieck coherator](grothendieck-elementary-expansion.md)

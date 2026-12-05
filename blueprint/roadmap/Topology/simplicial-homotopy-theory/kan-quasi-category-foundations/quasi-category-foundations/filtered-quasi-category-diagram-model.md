# Filtered diagrams of infinity-categories have strict quasi-category models

Let A be a U-small filtered ordinary poset and F:N(A)→Cat_U an infinity-functor. There is a strict ordinary diagram a↦C_a of U-small quasi-categories representing F, and its ordinary simplicial-set colimit represents colim_A F in Cat_U. Here $\mathrm{Cat}_{\mathcal U}$ is the localization of $\mathcal U$-small simplicial sets at categorical equivalences, and ordinary maps of the diagram are maps of simplicial sets.

## Proof sketch

The categorical model has functorial factorization and all its objects are cofibrant. Cisinski’s hereditary criterion and diagram-localization theorem identify the localization of strict A-diagrams with the full infinity-category of A-diagrams in its localization. Choose a strict representative and apply functorial inner-horn fibrant replacement objectwise; this remains a strict diagram and replaces its values by quasi-categories. Filtered colimits preserve categorical equivalences. Thus ordinary filtered colimit is homotopical, and its ordinary adjunction to the constant-diagram functor descends to the full localization adjunction; it computes the categorical colimit. Finite inner horns also show that this filtered simplicial-set colimit is a quasi-category.

## Depends on

- [Quasi-categories and inner horn fillers](../quasi-category.md)
- [Nerve of a category](../../nerve-of-category.md)
- [Adjunction of infinity-categories](../../../../CategoryTheory/higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Infinity-categorical localization at a class of maps](../../../../CategoryTheory/localization-of-categories/infinity-localizations/infinity-categorical-localization.md)

## Proof depends on

- [Bergner and Joyal presentations are Quillen equivalent](model-structures-and-fibrations/bergner-joyal-quillen-equivalence.md)
- [Functorial small object factorization with its filtered continuity](../../../homotopical-algebra/model-category-development/model-structure-recognition/functorial-small-object-argument.md)
- [Categorical equivalences of simplicial sets form a perfect class](../../../homotopical-algebra/model-category-development/model-structure-recognition/categorical-equivalences-perfect.md)

## Sources

- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition of 30 July 2026, DOI10.1017/9781108588737 — [source edition](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Definition 7.9.4, Example 7.9.6 and Theorem 7.9.8 (strict diagrams in a hereditary category).
- Jacob Lurie, Higher Topos Theory, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 2.2.5.1 (categorical model structure) and the proof of Proposition 3.2.2.8 (closure of categorical equivalences under filtered colimits).

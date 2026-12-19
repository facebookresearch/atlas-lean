# Effective epimorphisms generate regular covers

Let $C$ be preregular: given an effective epimorphism $Z\to Y$ and an arrow $X\to Y$, some effective epimorphism onto $X$ makes the composite factor through $Z$. An epimorphism is effective here if maps from its source agreeing on all pairs identified by it descend uniquely to its target. A sieve on $X$ covers in the regular topology exactly when it contains an effective epimorphism onto $X$.

## Idea

One arrow suffices as a witness. In sets a surjection does the job: all elements are accounted for, and its fibers specify the identifications.

## Statements

- [Effective epimorphisms generate regular covers](statement.md) — `CategoryTheory.regularTopology.mem_sieves_iff_hasEffectiveEpi`.

## In Mathlib

- [The equalizer condition on an effective epimorphism — `CategoryTheory.regularTopology.EqualizerCondition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/RegularSheaves.lean#L64 "CategoryTheory.regularTopology.EqualizerCondition")
- [Detecting preregularity by a functor — `CategoryTheory.Functor.reflects_preregular`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/ReflectsPreregular.lean#L30 "CategoryTheory.Functor.reflects_preregular")

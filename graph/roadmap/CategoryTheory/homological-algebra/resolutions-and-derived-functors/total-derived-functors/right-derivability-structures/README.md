# Right derivability structures

Let $C_1,C_2$ be categories with specified arrow classes $W_1,W_2$, and let $\Phi:C_1\to C_2$ send $W_1$ into $W_2$. It is a right derivability structure if each $Y$ in $C_2$ has a right resolution, meaning an object $X$ of $C_1$ and an arrow $Y\to\Phi(X)$ in $W_2$, and the canonical comparison square is Guitart exact. This is the square with $\Phi$ across the top, the canonical localizations at $W_1,W_2$ down the sides, and the induced functor between the localized categories across the bottom.

## Idea

A right resolution supplies replacements. Exactness of the square is the further condition ensuring that Kan extension along localization respects the comparison, rather than just matching individual objects.

## Statements

- [Right derivability structures](statement.md) (`CategoryTheory.LocalizerMorphism.IsRightDerivabilityStructure`)

## In Mathlib

- A localized equivalence gives this structure when each right-resolution category is connected, the induced functor on arrow categories admits right resolutions, and $W_2$ contains all identities: [`CategoryTheory.LocalizerMorphism.IsRightDerivabilityStructure.mk'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/DerivabilityStructure/Constructor.lean#L111 "CategoryTheory.LocalizerMorphism.IsRightDerivabilityStructure.mk'").
- A fully faithful functor $\Phi$ has a right derivability structure given functorial resolutions $i:1\to\Phi\rho$ with components in $W_2$, provided $W_1$ is the inverse image of $W_2$ and $W_2$ is multiplicative and has two-out-of-three: [`CategoryTheory.LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/DerivabilityStructure/OfFunctorialResolutions.lean#L121 "CategoryTheory.LocalizerMorphism.isRightDerivabilityStructure_of_functorial_resolutions").
- Transfer a right derivability structure from the top functor to the bottom of an invertibly commuting, Guitart-exact square when both vertical functors induce equivalences after localization, the right vertical functor is essentially surjective, and the bottom target class respects isomorphisms: [`CategoryTheory.LocalizerMorphism.isRightDerivabilityStructure_of_isLocalizedEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/DerivabilityStructure/OfLocalizedEquivalences.lean#L116 "CategoryTheory.LocalizerMorphism.isRightDerivabilityStructure_of_isLocalizedEquivalence").

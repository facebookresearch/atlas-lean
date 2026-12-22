# Right derivability structures

Let $C_1,C_2$ be categories with specified arrow classes $W_1,W_2$, and let $\Phi:C_1\to C_2$ send $W_1$ into $W_2$. It is a right derivability structure if each $Y$ in $C_2$ has a right resolution, meaning an object $X$ of $C_1$ and an arrow $Y\to\Phi(X)$ in $W_2$, and the canonical comparison square is Guitart exact. This is the square with $\Phi$ across the top, the canonical localizations at $W_1,W_2$ down the sides, and the induced functor between the localized categories across the bottom.

Source: Mathlib, [`CategoryTheory.LocalizerMorphism.IsRightDerivabilityStructure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/DerivabilityStructure/Basic.lean#L73 "CategoryTheory.LocalizerMorphism.IsRightDerivabilityStructure").

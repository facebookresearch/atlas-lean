# Comonads in bicategories: definition

For an endomorphism 1-cell $t:a\to a$, a comonad consists of a counit $t\Rightarrow 1_a$ and a comultiplication $t\Rightarrow tt$. Applying the counit to either factor after comultiplication gives the identity on $t$ using the appropriate unitor. Applying comultiplication to either factor gives the same iterated comultiplication after reassociating.

Source: Mathlib, [`CategoryTheory.Bicategory.Comonad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Monad/Basic.lean#L39 "CategoryTheory.Bicategory.Comonad").

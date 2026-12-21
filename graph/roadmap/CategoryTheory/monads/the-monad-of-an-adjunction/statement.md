# The monad of an adjunction

For an adjunction $L\dashv R$, its monad on the source of $L$ has endofunctor $RL$, unit the adjunction unit and multiplication at $X$ the map $R(\varepsilon_{LX}):RLRLX\to RLX$, where $\varepsilon$ is the counit.

Source: Mathlib, [`CategoryTheory.Adjunction.toMonad`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L48 "CategoryTheory.Adjunction.toMonad").

# Hom-set equivalences for universe-lifted modules

Fix a ring $R$ and universe levels $v,w$. The functor from left $R$-modules with carriers in universe $v$ to those with carriers in $\max(v,w)$ wraps each carrier in a larger-universe copy and acts on maps by wrapping their values. It is equipped with full-faithfulness data: for each pair $M,N$, its map on linear maps $M\to N$ is a bijection onto all linear maps between the two lifted modules. The inverse sends a map $h$ of lifts to the map that wraps its input, applies $h$, then unwraps the result.

Source: Mathlib, [`ModuleCat.fullyFaithfulUliftFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Ulift.lean#L45 "ModuleCat.fullyFaithfulUliftFunctor").

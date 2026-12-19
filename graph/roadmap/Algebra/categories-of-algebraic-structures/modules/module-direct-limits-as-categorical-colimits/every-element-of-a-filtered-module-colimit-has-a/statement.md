# Every element of a filtered module colimit has a stage representative

Let $R$ be a ring in universe $u$ and $J$ a small filtered category in universe $v$: it is nonempty, any two objects map to a common object, and parallel arrows can be equalized after postcomposition. Let $F$ be a diagram of left $R$-modules indexed by $J$ with carriers in $\max(u,v)$. In the colimit of the underlying additive groups, every element is the image of some $x\in F(j)$ for some object $j$ under the canonical map from that stage.

Source: Mathlib, [`ModuleCat.FilteredColimits.M.mk_surjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/FilteredColimits.lean#L53 "ModuleCat.FilteredColimits.M.mk_surjective").

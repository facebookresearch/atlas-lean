# Pure morphisms at a regular cardinal: definition

Let $f:X\to Y$ lie in a category and fix a regular cardinal $\kappa$ in a size universe. An object is $\kappa$-presentable if mapping out of it preserves small $\kappa$-filtered colimits in that universe. The arrow is $\kappa$-pure if, for every $t:A\to B$ between $\kappa$-presentable objects and every $l:A\to X$ and $r:B\to Y$ with $f\circ l=r\circ t$, there is $s:B\to X$ satisfying $s\circ t=l$.

Source: Mathlib, [`CategoryTheory.IsCardinalPure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Presentable/CardinalPure.lean#L50 "CategoryTheory.IsCardinalPure").

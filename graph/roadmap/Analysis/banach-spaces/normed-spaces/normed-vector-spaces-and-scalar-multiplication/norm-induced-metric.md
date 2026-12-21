# The metric induced by a norm

Let $E$ be a vector space over a normed field $K$. A norm $\|\cdot\|$ on $E$
makes its additive group a normed abelian group with metric
$d(x,y)=\|-x+y\|=\|x-y\|$ for all $x,y\in E$.

## Sources

- Mathlib, [`NormedAddCommGroup.ofCore`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Basic.lean#L697-L717), [the underlying distance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Basic.lean#L585-L588) and [`dist_eq_norm_sub`, the additive form of `dist_eq_norm_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Basic.lean#L864-L866).

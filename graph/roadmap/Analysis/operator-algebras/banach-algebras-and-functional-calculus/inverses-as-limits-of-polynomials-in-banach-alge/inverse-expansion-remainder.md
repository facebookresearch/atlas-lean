# Remainder in the expansion of an inverse

Let $R$ be a normed ring with identity, not necessarily commutative, in which $\sum_{j=0}^\infty u^{j+1}$ is summable for every $u\in R$ with $\|u\|<1$. Write $\operatorname{inv}(y)$ for the two-sided inverse of a unit $y$ and for $0$ if $y$ is not a unit.

For each unit $x\in R$ and integer $n\ge 0$, as $t\to 0$ in $R$,

$$
\operatorname{inv}(x+t)-\left(\sum_{j=0}^{n-1}(-x^{-1}t)^j\right)x^{-1}
=O(\|t\|^n).
$$

That is, the norm of the difference is bounded by $C\|t\|^n$ throughout some neighborhood of zero, with $C$ and the neighborhood allowed to depend on $x$ and $n$. For $n=0$ the sum is empty and $\|t\|^0=1$, including at zero.

## Sources

- Mathlib, [`NormedRing.inverse_add_norm_diff_nth_order`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/Units.lean#L161-L168), with the [ring hypotheses](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Ring/Units.lean#L39), [summability convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L280-L281) and [inverse convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L86).

# Adding two fractions over a common left denominator

Let a monoid $M$ act on an additive monoid $X$ on the left by endomorphisms of the additive monoid. Take a left Ore denominator submonoid $S\subseteq M$; commutativity of multiplication or of addition in $X$ is not assumed. Write $s^{-1}x$ for the class of $(s,x)$ in the localized action. For $x,y\in X$ and $s,t\in S$, suppose $u,v\in M$ satisfy $us=vt$ and the common product $us$ belongs to $S$. Then

$$
 s^{-1}x+t^{-1}y=(us)^{-1}(u\cdot x+v\cdot y).
$$

The denominator is the common **left** multiple. The multipliers $u$ and $v$ themselves need not belong to $S$, and the summands in the numerator retain their order.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), Proposition 4.8 and proof, p. 17, and Theorem 5.6, proof on pp. 23–24, for the common-denominator addition in a ring. The pinned result permits an action on an additive monoid and requires only that the common denominator, not the first multiplier, be in the denominator set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.oreDiv_add_char'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Basic.lean#L156 "OreLocalization.oreDiv_add_char'").

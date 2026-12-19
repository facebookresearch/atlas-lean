# The left Ore test in a ring without zero divisors

Let $R$ be a unital ring in which $xy=0$ implies $x=0$ or $y=0$, and let $S$ be any multiplicative submonoid of $R$. Left Ore denominator data on $S$ exist if and only if for each $r\in R$ and $s\in S$ one can find $a\in R$ and $u\in S$ satisfying

$$
 ur=as.
$$

In this criterion left reversibility is not an additional hypothesis. The ring need not be commutative, and $S$ need not consist of all the nonzero elements; the statement does not exclude $0\in S$.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), §§4.2–4.3, p. 15, for the two general conditions. The reduction to the single common-multiple test for a ring without zero divisors is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/OreSet.lean#L56 "OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors").

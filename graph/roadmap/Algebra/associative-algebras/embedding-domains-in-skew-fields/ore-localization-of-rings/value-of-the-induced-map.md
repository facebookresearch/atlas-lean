# Evaluating the induced homomorphism on a left fraction

Let $R,T$ be unital semirings, $S$ a multiplicative submonoid of $R$ equipped with left Ore denominator data, and $f:R\to T$ a unital semiring homomorphism. Suppose a monoid homomorphism $u:S\to T^\times$ is given whose underlying values in $T$ are $f(s)$. If $\widetilde f:S^{-1}R\to T$ is the induced semiring homomorphism for these data, then for every $s\in S$ and $r\in R$,

$$
 \widetilde f(s^{-1}r)=u(s)^{-1}f(r).
$$

The inverse unit is viewed in $T$ and multiplies on the left; neither semiring is required to be commutative.

## Sources

- Zoran Škoda, [*Noncommutative localization in noncommutative geometry*](https://arxiv.org/pdf/math/0403276v2), arXiv:math/0403276v2 (1 March 2005), proof of Proposition 4.16, p. 20, for a map into a target inverting the denominators, and Theorem 5.6, pp. 22–24, in the ring case. The stated formula uses the specified unit-valued map and allows semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OreLocalization.universalHom_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OreLocalization/Ring.lean#L158 "OreLocalization.universalHom_apply").
